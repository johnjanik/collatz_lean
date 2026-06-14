/*
 * littlewood_torus.c
 *
 * 2D Torus Scanner for Littlewood's Conjecture
 *
 * Computes the Littlewood product n · ||n·α|| · ||n·β|| for n = 1..N
 * where α = log₂5, β = log₂7, on a K×K torus grid.
 *
 * Grid: (frac(n·α), frac(n·β)) discretized into K×K cells.
 * Per-cell stats: min/max/mean of the Littlewood product, visit count.
 * Global: minimum product found, the n achieving it, CF context.
 *
 * Output CSVs:
 *   littlewood_torus_summary.csv  — global stats + top-10 minimal products
 *   littlewood_torus_cells.csv    — per-cell statistics
 *
 * Usage: ./littlewood_torus [--N <num>] [--K <grid>]
 *
 * Compile: gcc -O3 -march=native -fopenmp -o littlewood_torus littlewood_torus.c -lm
 */

#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <float.h>
#include <time.h>
#include <omp.h>

/* ── Constants ──────────────────────────────────────────────────────── */

/* High-precision values of log₂5 and log₂7 */
#define LOG2_5   2.32192809488736234787  /* log(5)/log(2) */
#define LOG2_7   2.80735492205760210186  /* log(7)/log(2) */

#define TOP_K    50    /* track top-K minimal products */

/* ── Data structures ────────────────────────────────────────────────── */

typedef struct {
    double   min_prod;     /* minimum Littlewood product in cell */
    double   max_prod;     /* maximum Littlewood product */
    double   sum_prod;     /* sum of products (for mean) */
    uint64_t count;        /* number of visits */
    int64_t  min_n;        /* n achieving minimum product */
} cell_stat_t;

/* Top-K tracker: keep smallest Littlewood products found globally */
typedef struct {
    double product;
    int64_t n;
    double frac_alpha;   /* fractional part n·α mod 1 */
    double frac_beta;    /* fractional part n·β mod 1 */
} top_entry_t;

/* ── Global state ───────────────────────────────────────────────────── */

static int64_t param_N = 1000000000LL;  /* default 1B */
static int     param_K = 100;            /* grid resolution */

/* ── Timer utility ──────────────────────────────────────────────────── */

static struct timespec _ts;
static void tic(void) { clock_gettime(CLOCK_MONOTONIC, &_ts); }
static double toc(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (now.tv_sec - _ts.tv_sec) + 1e-9 * (now.tv_nsec - _ts.tv_nsec);
}

static void fmt_time(double s, char *buf, size_t len)
{
    if (s < 60)
        snprintf(buf, len, "%5.1fs", s);
    else if (s < 3600)
        snprintf(buf, len, "%dm%02ds", (int)(s / 60), (int)s % 60);
    else
        snprintf(buf, len, "%dh%02dm%02ds",
                 (int)(s / 3600), ((int)s % 3600) / 60, (int)s % 60);
}

/* ── Distance to nearest integer: ||x|| = min(frac(x), 1 - frac(x)) ── */

static inline double frac_dist(double x)
{
    double f = x - floor(x);     /* fractional part in [0, 1) */
    return f <= 0.5 ? f : 1.0 - f;
}

/* ── Insert into sorted top-K array (ascending by product) ──────────── */

static void top_insert(top_entry_t *top, int *top_len, int top_cap,
                        double product, int64_t n, double fa, double fb)
{
    if (*top_len < top_cap) {
        /* Array not full: insert at end then bubble up */
        top[*top_len] = (top_entry_t){product, n, fa, fb};
        (*top_len)++;
        /* Sort by insertion (small array) */
        for (int i = *top_len - 1; i > 0; i--) {
            if (top[i].product < top[i-1].product) {
                top_entry_t tmp = top[i];
                top[i] = top[i-1];
                top[i-1] = tmp;
            } else break;
        }
    } else if (product < top[top_cap - 1].product) {
        /* Replace largest (last) entry */
        top[top_cap - 1] = (top_entry_t){product, n, fa, fb};
        /* Bubble down to correct position */
        for (int i = top_cap - 1; i > 0; i--) {
            if (top[i].product < top[i-1].product) {
                top_entry_t tmp = top[i];
                top[i] = top[i-1];
                top[i-1] = tmp;
            } else break;
        }
    }
}

/* ── Main computation ──────────────────────────────────────────────── */

static void compute_torus(void)
{
    int K = param_K;
    int64_t N = param_N;
    int64_t grid_size = (int64_t)K * K;

    printf("\n── Computing Littlewood products on %d×%d torus ──────────────────────\n", K, K);
    printf("  N = %ld, α = log₂5 = %.15f, β = log₂7 = %.15f\n",
           (long)N, LOG2_5, LOG2_7);

    int nthreads = omp_get_max_threads();
    printf("  OpenMP: %d threads\n", nthreads);
    printf("  Grid: %d×%d = %ld cells (%.1f MB per copy)\n",
           K, K, (long)grid_size,
           grid_size * sizeof(cell_stat_t) / (1024.0 * 1024));

    tic();

    /* Global merged grid */
    cell_stat_t *global_grid = (cell_stat_t *)malloc(grid_size * sizeof(cell_stat_t));
    if (!global_grid) { fprintf(stderr, "Failed to allocate global grid\n"); exit(1); }
    for (int64_t c = 0; c < grid_size; c++) {
        global_grid[c].min_prod = DBL_MAX;
        global_grid[c].max_prod = 0;
        global_grid[c].sum_prod = 0;
        global_grid[c].count = 0;
        global_grid[c].min_n = 0;
    }

    /* Per-thread top-K arrays and private grids */
    cell_stat_t **thr_grids = (cell_stat_t **)calloc(nthreads, sizeof(cell_stat_t *));
    top_entry_t **thr_tops = (top_entry_t **)calloc(nthreads, sizeof(top_entry_t *));
    int *thr_top_lens = (int *)calloc(nthreads, sizeof(int));

    for (int t = 0; t < nthreads; t++) {
        thr_grids[t] = (cell_stat_t *)malloc(grid_size * sizeof(cell_stat_t));
        if (!thr_grids[t]) { fprintf(stderr, "Failed to allocate thread grid\n"); exit(1); }
        for (int64_t c = 0; c < grid_size; c++) {
            thr_grids[t][c].min_prod = DBL_MAX;
            thr_grids[t][c].max_prod = 0;
            thr_grids[t][c].sum_prod = 0;
            thr_grids[t][c].count = 0;
            thr_grids[t][c].min_n = 0;
        }
        thr_tops[t] = (top_entry_t *)calloc(TOP_K, sizeof(top_entry_t));
        thr_top_lens[t] = 0;
    }

    /* Global stats */
    double global_min = DBL_MAX;
    int64_t global_min_n = 0;
    double global_sum = 0;
    double global_sum_log = 0;  /* sum of log(product) for geometric mean */
    int64_t global_count = 0;

    /* Progress tracking */
    double last_report = 0;

    /* ── Parallel scan ────────────────────────────────────────────── */

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        cell_stat_t *my_grid = thr_grids[tid];
        top_entry_t *my_top = thr_tops[tid];
        int my_top_len = 0;

        double my_min = DBL_MAX;
        int64_t my_min_n = 0;
        double my_sum = 0;
        double my_sum_log = 0;
        int64_t my_count = 0;

        #pragma omp for schedule(dynamic, 4096)
        for (int64_t n = 1; n <= N; n++) {
            double na = (double)n * LOG2_5;
            double nb = (double)n * LOG2_7;

            double da = frac_dist(na);
            double db = frac_dist(nb);

            /* Littlewood product: n · ||n·α|| · ||n·β|| */
            double prod = (double)n * da * db;

            /* Torus cell: fractional parts discretized */
            double fa = na - floor(na);  /* frac(n·α) in [0,1) */
            double fb = nb - floor(nb);  /* frac(n·β) in [0,1) */
            int ci = (int)(fa * K);
            int cj = (int)(fb * K);
            if (ci >= K) ci = K - 1;
            if (cj >= K) cj = K - 1;
            int64_t cell = (int64_t)ci * K + cj;

            /* Update cell stats */
            my_grid[cell].count++;
            my_grid[cell].sum_prod += prod;
            if (prod < my_grid[cell].min_prod) {
                my_grid[cell].min_prod = prod;
                my_grid[cell].min_n = n;
            }
            if (prod > my_grid[cell].max_prod) {
                my_grid[cell].max_prod = prod;
            }

            /* Global tracking */
            my_count++;
            my_sum += prod;
            if (prod > 0) my_sum_log += log(prod);

            if (prod < my_min) {
                my_min = prod;
                my_min_n = n;
            }

            /* Top-K insertion */
            top_insert(my_top, &my_top_len, TOP_K, prod, n, fa, fb);

            /* Progress (thread 0) */
            if (tid == 0 && (n & 0xFFFFF) == 0) {
                double now = toc();
                if (now - last_report >= 1.0) {
                    double frac = (double)n / (double)N;
                    char el[32], et[32];
                    fmt_time(now, el, sizeof(el));
                    double eta = (frac > 0.001) ? now * (1.0 - frac) / frac : 0;
                    fmt_time(eta, et, sizeof(et));

                    int bw = 30;
                    int filled = (int)(frac * bw + 0.5);
                    char bar[32];
                    for (int i = 0; i < bw; i++)
                        bar[i] = (i < filled) ? '#' : '.';
                    bar[bw] = '\0';

                    printf("\r  [%s] %5.1f%% | %s elapsed | ETA %s | min=%.6e at n=%ld",
                           bar, 100.0 * frac, el, et, my_min, (long)my_min_n);
                    fflush(stdout);
                    last_report = now;
                }
            }
        }

        thr_top_lens[tid] = my_top_len;

        /* Merge per-thread into global */
        #pragma omp critical
        {
            for (int64_t c = 0; c < grid_size; c++) {
                if (my_grid[c].count == 0) continue;
                global_grid[c].count += my_grid[c].count;
                global_grid[c].sum_prod += my_grid[c].sum_prod;
                if (my_grid[c].min_prod < global_grid[c].min_prod) {
                    global_grid[c].min_prod = my_grid[c].min_prod;
                    global_grid[c].min_n = my_grid[c].min_n;
                }
                if (my_grid[c].max_prod > global_grid[c].max_prod) {
                    global_grid[c].max_prod = my_grid[c].max_prod;
                }
            }
            if (my_min < global_min) {
                global_min = my_min;
                global_min_n = my_min_n;
            }
            global_sum += my_sum;
            global_sum_log += my_sum_log;
            global_count += my_count;
        }
    }
    /* end parallel */

    printf("\r  [##############################] 100.0%% | done                                    \n");

    double dt = toc();
    char el[32];
    fmt_time(dt, el, sizeof(el));
    printf("  Scan complete: %s, %ld values processed\n", el, (long)global_count);

    /* Merge top-K arrays */
    top_entry_t *merged_top = (top_entry_t *)calloc(TOP_K, sizeof(top_entry_t));
    int merged_len = 0;
    for (int t = 0; t < nthreads; t++) {
        for (int i = 0; i < thr_top_lens[t]; i++) {
            top_insert(merged_top, &merged_len, TOP_K,
                       thr_tops[t][i].product, thr_tops[t][i].n,
                       thr_tops[t][i].frac_alpha, thr_tops[t][i].frac_beta);
        }
    }

    /* ── Print report ─────────────────────────────────────────────── */

    printf("\n========================================================================\n");
    printf("LITTLEWOOD TORUS SCAN — RESULTS\n");
    printf("========================================================================\n");
    printf("N = %ld, K = %d, α = log₂5, β = log₂7\n", (long)N, K);
    printf("\nGlobal minimum product: %.10e at n = %ld\n", global_min, (long)global_min_n);
    printf("Mean product: %.10e\n", global_sum / global_count);
    printf("Geometric mean product: %.10e\n", exp(global_sum_log / global_count));

    /* Decay analysis: compare with O(1/log n) and O(1/n^ε) */
    if (global_min_n > 1) {
        double log_n = log((double)global_min_n);
        printf("\nDecay analysis at n_min = %ld:\n", (long)global_min_n);
        printf("  product = %.10e\n", global_min);
        printf("  1/log(n) = %.10e (ratio = %.4f)\n",
               1.0 / log_n, global_min * log_n);
        printf("  1/log²(n) = %.10e (ratio = %.4f)\n",
               1.0 / (log_n * log_n), global_min * log_n * log_n);
        for (double eps = 0.1; eps <= 0.5; eps += 0.1) {
            double bound = pow((double)global_min_n, -eps);
            printf("  1/n^%.1f = %.10e (ratio = %.4f)\n",
                   eps, bound, global_min / bound);
        }

        /* Fractional part analysis */
        double na = (double)global_min_n * LOG2_5;
        double nb = (double)global_min_n * LOG2_7;
        printf("\nAt n_min: frac(n·α) = %.15f, ||n·α|| = %.15e\n",
               na - floor(na), frac_dist(na));
        printf("          frac(n·β) = %.15f, ||n·β|| = %.15e\n",
               nb - floor(nb), frac_dist(nb));
    }

    /* Top-K table */
    printf("\nTop %d smallest Littlewood products:\n", merged_len);
    printf("  %-4s  %-14s  %-14s  %-14s  %-14s\n",
           "rank", "n", "product", "||n·α||", "||n·β||");
    printf("  ──────────────────────────────────────────────────────────────────\n");
    for (int i = 0; i < merged_len && i < 20; i++) {
        double na = (double)merged_top[i].n * LOG2_5;
        double nb = (double)merged_top[i].n * LOG2_7;
        printf("  %-4d  %-14ld  %.8e  %.8e  %.8e\n",
               i + 1, (long)merged_top[i].n,
               merged_top[i].product,
               frac_dist(na), frac_dist(nb));
    }

    /* Cell statistics summary */
    int64_t occupied = 0, empty = 0;
    double cell_min_of_min = DBL_MAX;
    for (int64_t c = 0; c < grid_size; c++) {
        if (global_grid[c].count > 0) {
            occupied++;
            if (global_grid[c].min_prod < cell_min_of_min)
                cell_min_of_min = global_grid[c].min_prod;
        } else {
            empty++;
        }
    }
    printf("\nGrid occupancy: %ld/%ld cells occupied (%.1f%%), %ld empty\n",
           (long)occupied, (long)grid_size,
           100.0 * occupied / grid_size, (long)empty);

    /* ── Write CSVs ───────────────────────────────────────────────── */

    printf("\n── Writing CSV files ──────────────────────────────────────────────────\n");

    /* Summary CSV */
    FILE *f = fopen("littlewood_torus_summary.csv", "w");
    if (!f) { perror("littlewood_torus_summary.csv"); goto cleanup; }
    fprintf(f, "rank,n,product,frac_alpha,frac_beta,dist_alpha,dist_beta\n");
    for (int i = 0; i < merged_len; i++) {
        double na = (double)merged_top[i].n * LOG2_5;
        double nb = (double)merged_top[i].n * LOG2_7;
        fprintf(f, "%d,%ld,%.15e,%.15f,%.15f,%.15e,%.15e\n",
                i + 1, (long)merged_top[i].n,
                merged_top[i].product,
                merged_top[i].frac_alpha,
                merged_top[i].frac_beta,
                frac_dist(na), frac_dist(nb));
    }
    fclose(f);
    printf("  littlewood_torus_summary.csv written (%d entries)\n", merged_len);

    /* Cells CSV */
    f = fopen("littlewood_torus_cells.csv", "w");
    if (!f) { perror("littlewood_torus_cells.csv"); goto cleanup; }
    fprintf(f, "cell_i,cell_j,count,min_prod,max_prod,mean_prod,min_n\n");
    for (int i = 0; i < K; i++) {
        for (int j = 0; j < K; j++) {
            int64_t c = (int64_t)i * K + j;
            if (global_grid[c].count == 0) continue;
            double mean = global_grid[c].sum_prod / global_grid[c].count;
            fprintf(f, "%d,%d,%lu,%.15e,%.15e,%.15e,%ld\n",
                    i, j, (unsigned long)global_grid[c].count,
                    global_grid[c].min_prod,
                    global_grid[c].max_prod,
                    mean,
                    (long)global_grid[c].min_n);
        }
    }
    fclose(f);
    printf("  littlewood_torus_cells.csv written\n");

cleanup:
    /* Free memory */
    free(global_grid);
    free(merged_top);
    for (int t = 0; t < nthreads; t++) {
        free(thr_grids[t]);
        free(thr_tops[t]);
    }
    free(thr_grids);
    free(thr_tops);
    free(thr_top_lens);

    printf("\n========================================================================\n");
    printf("Done.\n");
}

/* ── Command-line parsing ──────────────────────────────────────────── */

static void parse_args(int argc, char **argv)
{
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--N") == 0 && i + 1 < argc) {
            param_N = atol(argv[++i]);
        } else if (strcmp(argv[i], "--K") == 0 && i + 1 < argc) {
            param_K = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            printf("Usage: %s [--N <num>] [--K <grid_size>]\n", argv[0]);
            printf("  --N <num>        Range 1..N (default: 1000000000)\n");
            printf("  --K <grid_size>  Torus grid K×K (default: 100)\n");
            exit(0);
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            exit(1);
        }
    }

    if (param_N < 1) { fprintf(stderr, "N must be >= 1\n"); exit(1); }
    if (param_K < 2 || param_K > 10000) {
        fprintf(stderr, "K must be 2..10000\n"); exit(1);
    }
}

/* ── Main ──────────────────────────────────────────────────────────── */

int main(int argc, char **argv)
{
    parse_args(argc, argv);

    printf("========================================================================\n");
    printf("LITTLEWOOD TORUS SCANNER\n");
    printf("========================================================================\n");
    printf("Computes n · ||n·log₂5|| · ||n·log₂7|| for n = 1..%ld\n", (long)param_N);
    printf("Grid: %d×%d torus, OpenMP threads: %d\n",
           param_K, param_K, omp_get_max_threads());

    compute_torus();

    return 0;
}
