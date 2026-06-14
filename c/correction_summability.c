/*
 * correction_summability.c — Empirical correction-summability norm for Collatz
 *
 * Implements the top-ranked direction of notes_1.md: the exact object behind
 * the corrected Section 4 is the correction ratio / partial sum
 *
 *     S_k = sum_{m=0}^{k-1} 2^{-(w(tau_k) - w(tau_{k-m}))}
 *         = sum_{j=1}^{k}   2^{ w(tau_j) - w(tau_k) },
 *
 * where w(tau_k) = nu2 - log2(3)*nu3 sampled at odd-step times tau_k.
 * Writing b_{k-1} = v2(3*x+1) for the number of halvings after the previous
 * odd step, w(tau_k) - w(tau_{k-1}) = b_{k-1} - log2(3), so S obeys the EXACT
 * O(1) recurrence
 *
 *     S_k = 1 + 3 * 2^{-b_{k-1}} * S_{k-1},     S_1 = 1.
 *
 * A danger step (b=1) multiplies S by 3/2; a safe step (b>=2) contracts it by
 * <= 3/4. The correction-summability norm of an orbit is
 *
 *     N(n) = max_k S_k.
 *
 * Bounded correction ratio  <=>  N(n) < infinity (trivially finite for orbits
 * that reach 1; the question is HOW N(n) grows with n, and what drives it).
 *
 * We also record the max backward deficit (max drawdown of the walk)
 *     B(n) = max_k ( max_{j<=k} w(tau_j) - w(tau_k) ),
 * which bounds the single largest summand (2^{B(n)}), the longest hard-danger
 * run (consecutive b=1), the total stopping time, the odd-step count, and the
 * maximum excursion.
 *
 * Output CSVs:
 *   correction_summability_summary.csv   global statistics
 *   correction_summability_growth.csv    max N (and B, danger run) per log2(n) bracket
 *   correction_summability_hist.csv      histogram of log2(N) and of B
 *   correction_summability_extremes.csv  top-K orbits by N(n) with diagnostics
 *
 * Compile: gcc -O3 -march=native -fopenmp -o correction_summability correction_summability.c -lm
 * Usage:   ./correction_summability [N]          (default 10^7)
 */

#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
#include <omp.h>

/* ---------- constants ---------- */
static const double LOG2_3 = 1.5849625007211561815;  /* log2(3) */
#define NBRACKET   64       /* brackets by floor(log2(n)) */
#define NHIST      128      /* histogram bins for floor(log2(N)) */
#define BHIST      256      /* histogram bins for floor(B) */
#define TOP_K      40       /* extremes to keep */

/* 3 * 2^{-b} table, b = 0..127 */
static double g3pow[128];

/* ---------- timer ---------- */
static struct timespec _ts;
static void tic(void) { clock_gettime(CLOCK_MONOTONIC, &_ts); }
static double toc(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (now.tv_sec - _ts.tv_sec) + 1e-9 * (now.tv_nsec - _ts.tv_nsec);
}

/* ---------- per-orbit result ---------- */
typedef struct {
    double   norm;        /* N(n) = max_k S_k */
    double   bdef;        /* B(n) = max backward deficit (drawdown) */
    int      maxrun;      /* longest run of consecutive b=1 (hard danger) */
    int      odd_steps;   /* number of odd steps (K) */
    int      stop;        /* total Collatz steps to reach 1 */
} orbit_t;

/* Run the Collatz orbit of n>=1, compute correction-summability diagnostics. */
static inline orbit_t analyze(uint64_t n) {
    orbit_t r = {1.0, 0.0, 0, 0, 0};
    unsigned __int128 x = n;
    int stop = 0;

    /* reduce to first odd value */
    if ((x & 1u) == 0) {
        int tz = 0;
        while ((x & 1u) == 0) { x >>= 1; tz++; }
        stop += tz;
    }
    if (x == 1) { r.odd_steps = 1; r.stop = stop; return r; }

    double w = 0.0;        /* walk relative to first odd value (offset cancels in diffs) */
    double S = 1.0;        /* S_1 */
    double wmax = 0.0;     /* running max of w */
    double Nnorm = 1.0;    /* max S */
    double Bdef = 0.0;     /* max (wmax - w) */
    int    K = 1;          /* odd-step count */
    int    run = 0, maxrun = 0;  /* current/longest b=1 run */

    while (x != 1) {
        /* odd step at x: 3x+1, then strip halvings */
        x = 3u * x + 1u;
        int b = 0;
        while ((x & 1u) == 0) { x >>= 1; b++; }
        stop += 1 + b;     /* one odd step + b halvings */

        /* danger run tracking */
        if (b == 1) { run++; if (run > maxrun) maxrun = run; }
        else        { run = 0; }

        /* exact recurrence S_k = 1 + 3*2^{-b} * S_{k-1} */
        S = 1.0 + g3pow[b] * S;
        if (S > Nnorm) Nnorm = S;

        /* walk update and drawdown */
        w += (double)b - LOG2_3;
        if (w > wmax) wmax = w;
        else { double dd = wmax - w; if (dd > Bdef) Bdef = dd; }

        K++;
        if (K > 100000) break;   /* safety: no orbit below 10^12 is this long */
    }

    r.norm = Nnorm; r.bdef = Bdef; r.maxrun = maxrun;
    r.odd_steps = K; r.stop = stop;
    return r;
}

/* ---------- per-thread accumulators ---------- */
typedef struct {
    /* per log2(n) bracket: max norm, max B, max danger run, count */
    double  br_norm[NBRACKET];
    double  br_bdef[NBRACKET];
    int     br_run[NBRACKET];
    int64_t br_cnt[NBRACKET];
    /* histograms */
    int64_t hist_logN[NHIST];   /* index floor(log2(N)), clamped */
    int64_t hist_B[BHIST];      /* index floor(B), clamped */
    /* global sums */
    double  sum_logN;
    double  sum_B;
    int64_t count;
    /* top-K by norm (unsorted, keep min) */
    int     topc;
    double  top_norm[TOP_K];
    double  top_bdef[TOP_K];
    int     top_run[TOP_K];
    int     top_odd[TOP_K];
    int     top_stop[TOP_K];
    uint64_t top_n[TOP_K];
} acc_t;

static void acc_init(acc_t *a) { memset(a, 0, sizeof(*a)); }

static void acc_top_insert(acc_t *a, uint64_t n, const orbit_t *o) {
    if (a->topc < TOP_K) {
        int i = a->topc++;
        a->top_norm[i]=o->norm; a->top_bdef[i]=o->bdef; a->top_run[i]=o->maxrun;
        a->top_odd[i]=o->odd_steps; a->top_stop[i]=o->stop; a->top_n[i]=n;
        return;
    }
    /* find current minimum norm, replace if o is larger */
    int mi = 0; double mv = a->top_norm[0];
    for (int i = 1; i < TOP_K; i++) if (a->top_norm[i] < mv) { mv = a->top_norm[i]; mi = i; }
    if (o->norm > mv) {
        a->top_norm[mi]=o->norm; a->top_bdef[mi]=o->bdef; a->top_run[mi]=o->maxrun;
        a->top_odd[mi]=o->odd_steps; a->top_stop[mi]=o->stop; a->top_n[mi]=n;
    }
}

static inline int ilog2_u64(uint64_t v) { int r = 0; while (v >>= 1) r++; return r; }

int main(int argc, char **argv) {
    uint64_t N = (argc > 1) ? strtoull(argv[1], NULL, 10) : 10000000ULL;

    for (int b = 0; b < 128; b++) g3pow[b] = 3.0 * exp2(-(double)b);

    int nthreads = omp_get_max_threads();
    printf("correction_summability: N = %llu, threads = %d\n",
           (unsigned long long)N, nthreads);

    acc_t *accs = calloc(nthreads, sizeof(acc_t));
    for (int t = 0; t < nthreads; t++) acc_init(&accs[t]);

    tic();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        acc_t *a = &accs[tid];
        #pragma omp for schedule(static)
        for (uint64_t n = 1; n <= N; n++) {
            orbit_t o = analyze(n);
            int br = ilog2_u64(n); if (br >= NBRACKET) br = NBRACKET - 1;
            if (o.norm > a->br_norm[br]) a->br_norm[br] = o.norm;
            if (o.bdef > a->br_bdef[br]) a->br_bdef[br] = o.bdef;
            if (o.maxrun > a->br_run[br]) a->br_run[br] = o.maxrun;
            a->br_cnt[br]++;

            double lN = log2(o.norm);
            int hi = (int)floor(lN); if (hi < 0) hi = 0; if (hi >= NHIST) hi = NHIST-1;
            a->hist_logN[hi]++;
            int bi = (int)floor(o.bdef); if (bi < 0) bi = 0; if (bi >= BHIST) bi = BHIST-1;
            a->hist_B[bi]++;

            a->sum_logN += lN;
            a->sum_B    += o.bdef;
            a->count++;
            acc_top_insert(a, n, &o);
        }
    }

    double elapsed = toc();

    /* ---- merge ---- */
    acc_t g; acc_init(&g);
    for (int t = 0; t < nthreads; t++) {
        acc_t *a = &accs[t];
        for (int i = 0; i < NBRACKET; i++) {
            if (a->br_norm[i] > g.br_norm[i]) g.br_norm[i] = a->br_norm[i];
            if (a->br_bdef[i] > g.br_bdef[i]) g.br_bdef[i] = a->br_bdef[i];
            if (a->br_run[i]  > g.br_run[i])  g.br_run[i]  = a->br_run[i];
            g.br_cnt[i] += a->br_cnt[i];
        }
        for (int i = 0; i < NHIST; i++) g.hist_logN[i] += a->hist_logN[i];
        for (int i = 0; i < BHIST; i++) g.hist_B[i]    += a->hist_B[i];
        g.sum_logN += a->sum_logN; g.sum_B += a->sum_B; g.count += a->count;
        for (int i = 0; i < a->topc; i++) {
            orbit_t o = { a->top_norm[i], a->top_bdef[i], a->top_run[i],
                          a->top_odd[i], a->top_stop[i] };
            acc_top_insert(&g, a->top_n[i], &o);
        }
    }

    /* global max norm */
    double gmaxN = 0; uint64_t gmaxN_n = 0;
    for (int i = 0; i < g.topc; i++) if (g.top_norm[i] > gmaxN) { gmaxN = g.top_norm[i]; gmaxN_n = g.top_n[i]; }

    printf("done in %.2fs (%.1fM orbits/s)\n", elapsed, g.count/1e6/elapsed);
    printf("  max N(n) = %.6g at n = %llu\n", gmaxN, (unsigned long long)gmaxN_n);
    printf("  mean log2 N = %.4f, mean B = %.4f\n",
           g.sum_logN/g.count, g.sum_B/g.count);

    /* ---- write CSVs ---- */
    FILE *f;

    f = fopen("correction_summability_summary.csv", "w");
    fprintf(f, "N,orbits,max_norm,max_norm_n,mean_log2_norm,mean_bdef,seconds\n");
    fprintf(f, "%llu,%lld,%.10g,%llu,%.6f,%.6f,%.3f\n",
            (unsigned long long)N, (long long)g.count, gmaxN,
            (unsigned long long)gmaxN_n, g.sum_logN/g.count, g.sum_B/g.count, elapsed);
    fclose(f);

    f = fopen("correction_summability_growth.csv", "w");
    fprintf(f, "log2n_bracket,n_lo,n_hi,count,max_norm,log2_max_norm,max_bdef,max_danger_run\n");
    for (int i = 0; i < NBRACKET; i++) {
        if (g.br_cnt[i] == 0) continue;
        uint64_t lo = (i == 0) ? 1 : (1ULL << i);
        uint64_t hi = (1ULL << (i+1)) - 1;
        fprintf(f, "%d,%llu,%llu,%lld,%.10g,%.6f,%.6f,%d\n",
                i, (unsigned long long)lo, (unsigned long long)hi,
                (long long)g.br_cnt[i], g.br_norm[i],
                log2(g.br_norm[i]), g.br_bdef[i], g.br_run[i]);
    }
    fclose(f);

    f = fopen("correction_summability_hist.csv", "w");
    fprintf(f, "kind,bin,count\n");
    for (int i = 0; i < NHIST; i++) if (g.hist_logN[i]) fprintf(f, "log2_norm,%d,%lld\n", i, (long long)g.hist_logN[i]);
    for (int i = 0; i < BHIST; i++) if (g.hist_B[i])    fprintf(f, "bdef,%d,%lld\n", i, (long long)g.hist_B[i]);
    fclose(f);

    /* sort top-K descending by norm (simple selection) */
    f = fopen("correction_summability_extremes.csv", "w");
    fprintf(f, "rank,n,norm,log2_norm,bdef,danger_run,odd_steps,stop_time\n");
    int used[TOP_K]; memset(used, 0, sizeof(used));
    for (int rank = 0; rank < g.topc; rank++) {
        int bi = -1; double bv = -1;
        for (int i = 0; i < g.topc; i++) if (!used[i] && g.top_norm[i] > bv) { bv = g.top_norm[i]; bi = i; }
        used[bi] = 1;
        fprintf(f, "%d,%llu,%.10g,%.6f,%.6f,%d,%d,%d\n",
                rank+1, (unsigned long long)g.top_n[bi], g.top_norm[bi],
                log2(g.top_norm[bi]), g.top_bdef[bi], g.top_run[bi],
                g.top_odd[bi], g.top_stop[bi]);
    }
    fclose(f);

    free(accs);
    printf("wrote correction_summability_{summary,growth,hist,extremes}.csv\n");
    return 0;
}
