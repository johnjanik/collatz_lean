/*
 * littlewood_cfrac.c
 *
 * Simultaneous Continued Fraction Analysis for Littlewood's Conjecture
 *
 * Analyzes the simultaneous CF structure of (log₂5, log₂7):
 *   1. Single-variable CFs: convergents p_k/q_k for α=log₂5 and β=log₂7
 *   2. Simultaneous good approximants: n where BOTH ||n·α|| and ||n·β|| are small
 *   3. Product at convergents: n·||n·α||·||n·β|| at each CF denominator
 *   4. Baker bound comparison: Matveev lower bound vs actual linear form
 *
 * Output CSVs:
 *   littlewood_cfrac_convergents.csv   — CF convergents for α and β
 *   littlewood_cfrac_simultaneous.csv  — simultaneous good approximants
 *
 * Usage: ./littlewood_cfrac [--max-q <limit>] [--threshold <eps>]
 *
 * Compile: gcc -O3 -march=native -o littlewood_cfrac littlewood_cfrac.c -lm
 */

#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <float.h>

/* ── High-precision constants ──────────────────────────────────────── */

/* log₂5 = log(5)/log(2) */
#define LOG2_5   2.32192809488736234787031942948939017749023068394119902
/* log₂7 = log(7)/log(2) */
#define LOG2_7   2.80735492205760210186182956509824787948339676038054221
/* log(2), log(5), log(7) */
#define LN2      0.69314718055994530941723212145817656807550013436025525
#define LN5      1.60943791243410037460075933322618763952560135426851772
#define LN7      1.94591014905531330510535274344269764612007687461670358

/* ── Data structures ────────────────────────────────────────────────── */

#define MAX_CONVERGENTS 80

typedef struct {
    /* Convergent p/q with |α - p/q| ≈ 1/(q·q_{k+1}) */
    int64_t p;
    int64_t q;
    int64_t a;         /* partial quotient */
    double  approx;    /* p/q as double */
    double  error;     /* |α - p/q| */
    double  frac_dist; /* ||q·α|| */
} convergent_t;

typedef struct {
    int64_t n;
    double  dist_alpha;   /* ||n·α|| */
    double  dist_beta;    /* ||n·β|| */
    double  product;      /* n · ||n·α|| · ||n·β|| */
    int     source;       /* 0=search, 1=α-convergent, 2=β-convergent, 3=combo */
} simult_entry_t;

/* ── Parameters ─────────────────────────────────────────────────────── */

static int64_t param_max_q = 1000000000000LL;  /* search up to q ≈ 10^12 */
static double  param_threshold = 0.01;          /* ||n·α|| or ||n·β|| < threshold */
static int64_t param_search_N = 100000000LL;    /* brute force search range */

/* ── Distance to nearest integer ──────────────────────────────────── */

static inline double frac_dist(double x)
{
    double f = x - floor(x);
    return f <= 0.5 ? f : 1.0 - f;
}

/* ── Continued fraction expansion ──────────────────────────────────── */

/* Compute CF convergents of α using the standard recurrence.
 * Returns number of convergents computed. */
static int compute_cf(double alpha, convergent_t *conv, int max_conv, int64_t max_q)
{
    /* Extended precision: use the recurrence with doubles.
     * For convergents up to ~10^15 this is accurate enough. */
    double x = alpha;
    int64_t p_2 = 0, p_1 = 1;  /* p_{-2}, p_{-1} */
    int64_t q_2 = 1, q_1 = 0;  /* q_{-2}, q_{-1} */
    int count = 0;

    for (int k = 0; k < max_conv; k++) {
        int64_t a = (int64_t)floor(x);
        if (a < 0) a = 0;

        int64_t p = a * p_1 + p_2;
        int64_t q = a * q_1 + q_2;

        if (q > max_q || q < 0) break;  /* overflow or limit */

        conv[count].p = p;
        conv[count].q = q;
        conv[count].a = a;
        conv[count].approx = (q > 0) ? (double)p / (double)q : 0;
        conv[count].error = fabs(alpha - conv[count].approx);
        conv[count].frac_dist = frac_dist((double)q * alpha);
        count++;

        /* Next iteration: x = 1/(x - a) */
        double frac = x - (double)a;
        if (fabs(frac) < 1e-14) break;  /* exact rational or precision limit */
        x = 1.0 / frac;

        p_2 = p_1; p_1 = p;
        q_2 = q_1; q_1 = q;
    }

    return count;
}

/* ── Baker/Matveev lower bound for |b₁·log2 + b₂·log5 + b₃·log7| ── */

/* Matveev (2000): For algebraic α₁,α₂,α₃ of heights A₁,A₂,A₃ and
 * integer coefficients of height ≤ H:
 *   |Λ| > exp(-C · log(A₁)·log(A₂)·log(A₃) · log(H))
 * where C depends on the number of variables and degree.
 *
 * For (2,5,7): A₁=2, A₂=5, A₃=7, degree D=1 (rationals).
 * Simplified bound: |Λ| > exp(-C₃ · (log H)^4) where C₃ ≈ 2.8 × 10^9
 * (from Matveev's general n=3 formula).
 *
 * We use a less precise but practical estimate. */

static double matveev_lower_bound(int64_t b1, int64_t b2, int64_t b3)
{
    int64_t H = labs(b1);
    if (labs(b2) > H) H = labs(b2);
    if (labs(b3) > H) H = labs(b3);
    if (H < 2) H = 2;

    /* Matveev constant for 3 logarithms of rationals:
     * C₃ ≈ 1.4 × 30^6 × 3^{4.5} × 1 × (1 + log 1) × log(2)·log(5)·log(7)
     * Simplified: use C = 2.8e9 */
    double C = 2.8e9;
    double logH = log((double)H);
    return exp(-C * logH * logH * logH * logH);
}

/* Actual value of the linear form */
static double linear_form_value(int64_t b1, int64_t b2, int64_t b3)
{
    return (double)b1 * LN2 + (double)b2 * LN5 + (double)b3 * LN7;
}

/* ── Main computation ──────────────────────────────────────────────── */

static void analyze_cf(void)
{
    /* ── Step 1: Compute CF convergents for α = log₂5 and β = log₂7 ── */

    printf("\n── Step 1: Continued fraction convergents ─────────────────────────────\n");

    convergent_t alpha_conv[MAX_CONVERGENTS];
    convergent_t beta_conv[MAX_CONVERGENTS];

    int n_alpha = compute_cf(LOG2_5, alpha_conv, MAX_CONVERGENTS, param_max_q);
    int n_beta  = compute_cf(LOG2_7, beta_conv,  MAX_CONVERGENTS, param_max_q);

    printf("\n  α = log₂5: %d convergents (max q = %ld)\n", n_alpha,
           n_alpha > 0 ? (long)alpha_conv[n_alpha-1].q : 0L);
    printf("  %-4s  %-4s  %-16s  %-16s  %-14s  %-14s\n",
           "k", "a_k", "p_k", "q_k", "|α-p/q|", "||q·α||");
    printf("  ────────────────────────────────────────────────────────────────────\n");
    for (int k = 0; k < n_alpha; k++) {
        printf("  %-4d  %-4ld  %-16ld  %-16ld  %.8e  %.8e\n",
               k, (long)alpha_conv[k].a,
               (long)alpha_conv[k].p, (long)alpha_conv[k].q,
               alpha_conv[k].error, alpha_conv[k].frac_dist);
    }

    printf("\n  β = log₂7: %d convergents (max q = %ld)\n", n_beta,
           n_beta > 0 ? (long)beta_conv[n_beta-1].q : 0L);
    printf("  %-4s  %-4s  %-16s  %-16s  %-14s  %-14s\n",
           "k", "a_k", "p_k", "q_k", "|β-p/q|", "||q·β||");
    printf("  ────────────────────────────────────────────────────────────────────\n");
    for (int k = 0; k < n_beta; k++) {
        printf("  %-4d  %-4ld  %-16ld  %-16ld  %.8e  %.8e\n",
               k, (long)beta_conv[k].a,
               (long)beta_conv[k].p, (long)beta_conv[k].q,
               beta_conv[k].error, beta_conv[k].frac_dist);
    }

    /* ── Step 2: Littlewood product at convergent denominators ─────── */

    printf("\n── Step 2: Littlewood product at convergent denominators ──────────────\n");

    /* Allocate simultaneous entries */
    int max_simult = 10000;
    simult_entry_t *simult = (simult_entry_t *)calloc(max_simult, sizeof(simult_entry_t));
    int n_simult = 0;

    printf("\n  At α-convergent denominators q_k:\n");
    printf("  %-4s  %-14s  %-14s  %-14s  %-14s\n",
           "k", "q_k", "||q·α||", "||q·β||", "product");
    printf("  ──────────────────────────────────────────────────────────────────\n");
    for (int k = 0; k < n_alpha; k++) {
        int64_t q = alpha_conv[k].q;
        if (q == 0) continue;
        double da = frac_dist((double)q * LOG2_5);
        double db = frac_dist((double)q * LOG2_7);
        double prod = (double)q * da * db;
        printf("  %-4d  %-14ld  %.8e  %.8e  %.8e\n",
               k, (long)q, da, db, prod);

        if (n_simult < max_simult) {
            simult[n_simult++] = (simult_entry_t){q, da, db, prod, 1};
        }
    }

    printf("\n  At β-convergent denominators q_k:\n");
    printf("  %-4s  %-14s  %-14s  %-14s  %-14s\n",
           "k", "q_k", "||q·α||", "||q·β||", "product");
    printf("  ──────────────────────────────────────────────────────────────────\n");
    for (int k = 0; k < n_beta; k++) {
        int64_t q = beta_conv[k].q;
        if (q == 0) continue;
        double da = frac_dist((double)q * LOG2_5);
        double db = frac_dist((double)q * LOG2_7);
        double prod = (double)q * da * db;
        printf("  %-4d  %-14ld  %.8e  %.8e  %.8e\n",
               k, (long)q, da, db, prod);

        if (n_simult < max_simult) {
            simult[n_simult++] = (simult_entry_t){q, da, db, prod, 2};
        }
    }

    /* ── Step 3: Combinatorial search — products of α and β convergent q's ── */

    printf("\n── Step 3: Products of convergent denominators q_α · q_β ──────────────\n");
    printf("  %-8s  %-8s  %-14s  %-14s  %-14s  %-14s\n",
           "k_α", "k_β", "n=q_α·q_β", "||n·α||", "||n·β||", "product");
    printf("  ──────────────────────────────────────────────────────────────────\n");

    int combo_count = 0;
    for (int ka = 0; ka < n_alpha; ka++) {
        for (int kb = 0; kb < n_beta; kb++) {
            /* Product n = q_α · q_β */
            double n_d = (double)alpha_conv[ka].q * (double)beta_conv[kb].q;
            if (n_d > 1e15) continue;  /* beyond double precision */
            int64_t n = alpha_conv[ka].q * beta_conv[kb].q;
            if (n <= 0 || n > param_max_q) continue;

            double da = frac_dist((double)n * LOG2_5);
            double db = frac_dist((double)n * LOG2_7);
            double prod = (double)n * da * db;

            if (combo_count < 40) {
                printf("  %-8d  %-8d  %-14ld  %.8e  %.8e  %.8e\n",
                       ka, kb, (long)n, da, db, prod);
            }
            combo_count++;

            if (n_simult < max_simult) {
                simult[n_simult++] = (simult_entry_t){n, da, db, prod, 3};
            }

            /* Also try sums: q_α + q_β, |q_α - q_β| */
            int64_t n_sum = alpha_conv[ka].q + beta_conv[kb].q;
            if (n_sum > 0 && n_sum <= param_max_q) {
                da = frac_dist((double)n_sum * LOG2_5);
                db = frac_dist((double)n_sum * LOG2_7);
                prod = (double)n_sum * da * db;
                if (n_simult < max_simult && prod < 0.1) {
                    simult[n_simult++] = (simult_entry_t){n_sum, da, db, prod, 3};
                }
            }
        }
    }
    printf("  (%d combinations examined)\n", combo_count);

    /* ── Step 4: Baker/Matveev bound comparison ──────────────────────── */

    printf("\n── Step 4: Baker/Matveev bound comparison ─────────────────────────────\n");
    printf("  Testing linear forms b₁·log2 + b₂·log5 + b₃·log7:\n\n");
    printf("  %-8s  %-8s  %-8s  %-14s  %-14s  %-10s\n",
           "b₁", "b₂", "b₃", "|Λ| actual", "Matveev lower", "ratio");
    printf("  ──────────────────────────────────────────────────────────────────\n");

    /* Test at α-convergents: b₁·log2 + b₂·log5 = 0 means b₁ = q·log₂5 ≈ p
     * So the relevant linear form is p·log2 - q·log5 (which equals 0 + small) */
    for (int k = 2; k < n_alpha && k < 20; k++) {
        int64_t p = alpha_conv[k].p;
        int64_t q = alpha_conv[k].q;
        /* Form: p·log2 - q·log5 + 0·log7 */
        double actual = fabs(linear_form_value(p, -q, 0));
        double lower = matveev_lower_bound(p, -q, 0);
        printf("  %-8ld  %-8ld  %-8d  %.8e  %.8e  %.4e\n",
               (long)p, (long)(-q), 0, actual, lower, actual / lower);
    }
    printf("\n");
    for (int k = 2; k < n_beta && k < 20; k++) {
        int64_t p = beta_conv[k].p;
        int64_t q = beta_conv[k].q;
        /* Form: p·log2 + 0·log5 - q·log7 */
        double actual = fabs(linear_form_value(p, 0, -q));
        double lower = matveev_lower_bound(p, 0, -q);
        printf("  %-8ld  %-8d  %-8ld  %.8e  %.8e  %.4e\n",
               (long)p, 0, (long)(-q), actual, lower, actual / lower);
    }

    /* Test 3-variable forms near small integer relations */
    printf("\n  Three-variable forms near 2^a = 5^b · 7^c:\n");
    printf("  %-8s  %-8s  %-8s  %-14s  %-14s  %-10s\n",
           "a", "b", "c", "|Λ| actual", "Matveev lower", "ratio");
    printf("  ──────────────────────────────────────────────────────────────────\n");

    /* Search small (b,c) pairs and find best a */
    for (int b = 1; b <= 20; b++) {
        for (int c = 0; c <= 10; c++) {
            if (b == 0 && c == 0) continue;
            /* a ≈ b·log₂5 + c·log₂7 */
            double a_real = b * LOG2_5 + c * LOG2_7;
            int64_t a = (int64_t)round(a_real);
            if (a <= 0) continue;

            /* Form: a·log2 - b·log5 - c·log7 */
            double actual = fabs(linear_form_value(a, -b, -c));
            if (actual < 1e-3) {
                double lower = matveev_lower_bound(a, -b, -c);
                printf("  %-8ld  %-8d  %-8d  %.8e  %.8e  %.4e\n",
                       (long)a, -b, -c, actual, lower,
                       (lower > 0) ? actual / lower : 0);
            }
        }
    }

    /* ── Step 5: Brute force search for small simultaneous ||·|| ──── */

    printf("\n── Step 5: Brute force simultaneous approximants (N=%ld) ─────────────\n",
           (long)param_search_N);

    double best_prod = DBL_MAX;
    int64_t best_n = 0;
    int found_count = 0;

    printf("  %-14s  %-14s  %-14s  %-14s\n",
           "n", "||n·α||", "||n·β||", "product");
    printf("  ──────────────────────────────────────────────────────────────────\n");

    for (int64_t n = 1; n <= param_search_N; n++) {
        double da = frac_dist((double)n * LOG2_5);
        double db = frac_dist((double)n * LOG2_7);
        double prod = (double)n * da * db;

        if (prod < best_prod) {
            best_prod = prod;
            best_n = n;

            if (found_count < 50) {
                printf("  %-14ld  %.8e  %.8e  %.8e  *NEW MIN*\n",
                       (long)n, da, db, prod);
            }
            found_count++;

            if (n_simult < max_simult) {
                simult[n_simult++] = (simult_entry_t){n, da, db, prod, 0};
            }
        }
    }
    printf("\n  Best product in [1, %ld]: %.10e at n = %ld\n",
           (long)param_search_N, best_prod, (long)best_n);

    /* Decay rate analysis */
    if (best_n > 1) {
        double log_n = log((double)best_n);
        printf("\n  Decay analysis:\n");
        printf("    product · log(n) = %.6f\n", best_prod * log_n);
        printf("    product · log²(n) = %.6f\n", best_prod * log_n * log_n);
        printf("    product · n^0.1 = %.6f\n", best_prod * pow((double)best_n, 0.1));
    }

    /* ── Write CSVs ───────────────────────────────────────────────── */

    printf("\n── Writing CSV files ──────────────────────────────────────────────────\n");

    /* Convergents CSV */
    FILE *f = fopen("littlewood_cfrac_convergents.csv", "w");
    if (!f) { perror("littlewood_cfrac_convergents.csv"); goto cleanup; }
    fprintf(f, "variable,k,a_k,p_k,q_k,error,frac_dist,product\n");
    for (int k = 0; k < n_alpha; k++) {
        int64_t q = alpha_conv[k].q;
        double da = frac_dist((double)q * LOG2_5);
        double db = frac_dist((double)q * LOG2_7);
        double prod = (double)q * da * db;
        fprintf(f, "alpha,%d,%ld,%ld,%ld,%.15e,%.15e,%.15e\n",
                k, (long)alpha_conv[k].a,
                (long)alpha_conv[k].p, (long)alpha_conv[k].q,
                alpha_conv[k].error, alpha_conv[k].frac_dist, prod);
    }
    for (int k = 0; k < n_beta; k++) {
        int64_t q = beta_conv[k].q;
        double da = frac_dist((double)q * LOG2_5);
        double db = frac_dist((double)q * LOG2_7);
        double prod = (double)q * da * db;
        fprintf(f, "beta,%d,%ld,%ld,%ld,%.15e,%.15e,%.15e\n",
                k, (long)beta_conv[k].a,
                (long)beta_conv[k].p, (long)beta_conv[k].q,
                beta_conv[k].error, beta_conv[k].frac_dist, prod);
    }
    fclose(f);
    printf("  littlewood_cfrac_convergents.csv written\n");

    /* Simultaneous approximants CSV (sort by product) */
    /* Simple insertion sort (small array) */
    for (int i = 1; i < n_simult; i++) {
        simult_entry_t tmp = simult[i];
        int j = i - 1;
        while (j >= 0 && simult[j].product > tmp.product) {
            simult[j+1] = simult[j];
            j--;
        }
        simult[j+1] = tmp;
    }

    f = fopen("littlewood_cfrac_simultaneous.csv", "w");
    if (!f) { perror("littlewood_cfrac_simultaneous.csv"); goto cleanup; }
    fprintf(f, "n,dist_alpha,dist_beta,product,source\n");
    for (int i = 0; i < n_simult; i++) {
        const char *src;
        switch (simult[i].source) {
            case 1: src = "alpha_conv"; break;
            case 2: src = "beta_conv"; break;
            case 3: src = "combo"; break;
            default: src = "search"; break;
        }
        fprintf(f, "%ld,%.15e,%.15e,%.15e,%s\n",
                (long)simult[i].n,
                simult[i].dist_alpha, simult[i].dist_beta,
                simult[i].product, src);
    }
    fclose(f);
    printf("  littlewood_cfrac_simultaneous.csv written (%d entries)\n", n_simult);

cleanup:
    free(simult);

    printf("\n========================================================================\n");
    printf("Done.\n");
}

/* ── Command-line parsing ──────────────────────────────────────────── */

static void parse_args(int argc, char **argv)
{
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--max-q") == 0 && i + 1 < argc) {
            param_max_q = atol(argv[++i]);
        } else if (strcmp(argv[i], "--threshold") == 0 && i + 1 < argc) {
            param_threshold = atof(argv[++i]);
        } else if (strcmp(argv[i], "--search-N") == 0 && i + 1 < argc) {
            param_search_N = atol(argv[++i]);
        } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            printf("Usage: %s [--max-q <limit>] [--threshold <eps>] "
                   "[--search-N <num>]\n", argv[0]);
            printf("  --max-q <limit>      Max CF denominator (default: 10^12)\n");
            printf("  --threshold <eps>     Simultaneous threshold (default: 0.01)\n");
            printf("  --search-N <num>      Brute force search range (default: 10^8)\n");
            exit(0);
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            exit(1);
        }
    }
}

/* ── Main ──────────────────────────────────────────────────────────── */

int main(int argc, char **argv)
{
    parse_args(argc, argv);

    printf("========================================================================\n");
    printf("LITTLEWOOD CF ANALYSIS: SIMULTANEOUS APPROXIMATION OF (log₂5, log₂7)\n");
    printf("========================================================================\n");
    printf("Max CF denominator: %ld\n", (long)param_max_q);
    printf("Brute-force search range: N = %ld\n", (long)param_search_N);
    printf("α = log₂5 = %.15f\n", LOG2_5);
    printf("β = log₂7 = %.15f\n", LOG2_7);

    analyze_cf();

    return 0;
}
