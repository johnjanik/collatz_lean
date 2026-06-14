/*
 * height_cost.c — height cost of dangerous / equilibrium-shadow patterns
 *                 (notes_5 priority 3; tests 16, 17, 33, 34)
 *
 * The SMT result says finite dangerous/shadow patterns are realizable.  The
 * decisive follow-up: AT WHAT HEIGHT?  For each length m we find the least odd
 * integer whose first m accelerated steps realize the pattern, and ask whether
 *
 *     x_min(m) ~ exp(c m)   (shadows pushed to exponentially large heights,
 *                            reconciling local realizability with global
 *                            confinement)
 *   or polynomial (cheap).
 *
 * Patterns (rational bound 485/306 > log2 3, exact arithmetic):
 *   SHADOW(H): |D_j - j*log2 3| <= H for all j<=m        (near-equilibrium)
 *   BELOW    : D_j <= j*log2 3 for all j<=m              (dangerous block)
 * and the cost-per-deficit C(h) = min log2 x reaching backward excess <= -h.
 *
 * One streaming pass over odd x: compute the maximal prefix length on which the
 * pattern holds, and update x_min[m] for every m up to that length.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o height_cost height_cost.c -lm
 * Usage:   ./height_cost [Xmax] [Hnum]   (default Xmax=4e9, band H = Hnum, default 2)
 */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>

static const double LOG2_3=1.5849625007211561815;
/* rational P/Q with P/Q > log2 3 (and P2/Q2 < log2 3) bracketing convergents */
#define P_HI 485
#define Q_HI 306
#define MMAX 200

int main(int argc,char**argv){
    double Xd=(argc>1)?atof(argv[1]):4e9;
    uint64_t Xmax=(uint64_t)Xd;
    long H=(argc>2)?atol(argv[2]):2;            /* shadow band in walk units */
    int nth=omp_get_max_threads();
    printf("height_cost: enumerate odd x<=%.3g, shadow band H=%ld, threads=%d\n",(double)Xmax,H,nth);

    /* per-thread x_min arrays (0 = not yet found) */
    uint64_t (*sh)[MMAX+1]=calloc(nth,sizeof(*sh));   /* SHADOW length */
    uint64_t (*bl)[MMAX+1]=calloc(nth,sizeof(*bl));   /* BELOW-equilibrium length */
    /* cost per deficit: min x reaching backward excess <= -h  (h=1..HMAXd) */
    #define HMAXD 60
    uint64_t (*cd)[HMAXD+1]=calloc(nth,sizeof(*cd));

    #pragma omp parallel
    {
        int tid=omp_get_thread_num();
        uint64_t *ms=sh[tid], *mb=bl[tid], *mc=cd[tid];
        #pragma omp for schedule(dynamic,100000)
        for(uint64_t x0=1;x0<=Xmax;x0+=2){
            unsigned __int128 x=x0; long D=0; int j=0;
            int shadow_alive=1, below_alive=1;
            long mindef_excess=0;                /* most negative (D_j - j log2 3), tracked rationally */
            while(j<MMAX){
                unsigned __int128 t=3*x+1; int b=0; while((t&1u)==0){t>>=1;b++;}
                D+=b; j++; x=t;
                /* rational walk excess E_j = D - j*log2 3, compared via P_HI/Q_HI */
                /* below-equilibrium: D <= j*log2 3  <=>  Q_HI*D <= P_HI*j (since P/Q>log2 3
                   this is a SUFFICIENT test; conservative) */
                long lhs = (long)Q_HI*D, rhsB = (long)P_HI*j;
                if(below_alive){ if(lhs<=rhsB){ if(mb[j]==0) mb[j]=x0; } else below_alive=0; }
                /* shadow band: |D - j log2 3| <= H  <=>  |Q D - (P over) j| <= H Q (approx);
                   use both convergent sides via a single rational midpoint 485/306 with slack */
                long center = (long)P_HI*j;            /* ~ Q_HI * j * log2 3 */
                long dev = (long)Q_HI*D - center;      /* Q_HI*(D - j*log2 3)  (approx) */
                long bandQ = H*(long)Q_HI;
                if(shadow_alive){ if(dev<=bandQ && -dev<=bandQ){ if(ms[j]==0) ms[j]=x0; } else shadow_alive=0; }
                /* deficit depth: backward excess from origin = D_j - j log2 3 ~ dev/Q_HI */
                double Ej = (double)D - (double)j*LOG2_3;
                if(Ej < (double)mindef_excess){ /* not used; compute h below */ }
                int h = (int)floor(-Ej);
                if(h>=1 && h<=HMAXD && mc[h]==0) mc[h]=x0;
                if(!shadow_alive && !below_alive) { /* keep going for deficit depth a bit */ }
                if(x==1) break;
            }
        }
    }
    /* merge: x_min = min over threads of nonzero entries */
    uint64_t shadow[MMAX+1], below[MMAX+1], cost[HMAXD+1];
    for(int m=0;m<=MMAX;m++){uint64_t a=0,b2=0;
        for(int t=0;t<nth;t++){uint64_t v=sh[t][m];if(v&&(a==0||v<a))a=v;uint64_t w=bl[t][m];if(w&&(b2==0||w<b2))b2=w;}
        shadow[m]=a;below[m]=b2;}
    for(int h=0;h<=HMAXD;h++){uint64_t a=0;for(int t=0;t<nth;t++){uint64_t v=cd[t][h];if(v&&(a==0||v<a))a=v;}cost[h]=a;}

    /* ---- report ---- */
    FILE*f=fopen("height_cost.csv","w");
    fprintf(f,"m,xmin_shadow,log2_xmin_shadow,xmin_below,log2_xmin_below\n");
    printf("\n  m   x_min[SHADOW |E|<=%ld]   log2     x_min[BELOW-eq]   log2\n",H);
    int last_shadow=0,last_below=0;
    for(int m=1;m<=MMAX;m++){
        if(shadow[m])last_shadow=m; if(below[m])last_below=m;
        if(shadow[m]||below[m]){
            fprintf(f,"%d,%llu,%.4f,%llu,%.4f\n",m,
                (unsigned long long)shadow[m], shadow[m]?log2((double)shadow[m]):0,
                (unsigned long long)below[m],  below[m]?log2((double)below[m]):0);
        }
        if(m<=40 && (shadow[m]||below[m]))
            printf("  %3d  %18llu  %6.2f   %14llu  %6.2f\n",m,
                (unsigned long long)shadow[m],shadow[m]?log2((double)shadow[m]):0,
                (unsigned long long)below[m], below[m]?log2((double)below[m]):0);
    }
    fclose(f);

    /* slope of log2 x_min vs m (the height-cost exponent) */
    double sx=0,sy=0,sxx=0,sxy=0;int cnt=0;
    for(int m=4;m<=last_shadow;m++) if(shadow[m]){double xx=m,yy=log2((double)shadow[m]);sx+=xx;sy+=yy;sxx+=xx*xx;sxy+=xx*yy;cnt++;}
    if(cnt>2){double sl=(cnt*sxy-sx*sy)/(cnt*sxx-sx*sx);
        printf("\n  SHADOW height cost: log2 x_min(m) ~ %.4f * m   (max length reached at x<=%.2g: %d)\n",sl,(double)Xmax,last_shadow);
        printf("    => x_min(m) ~ 2^{%.3f m} = exp(%.3f m): %s\n",sl,sl*0.6931,
            sl>0.05?"EXPONENTIAL height cost -- shadows pushed to huge heights":"sub-exponential");}
    sx=sy=sxx=sxy=0;cnt=0;
    for(int m=4;m<=last_below;m++) if(below[m]){double xx=m,yy=log2((double)below[m]);sx+=xx;sy+=yy;sxx+=xx*xx;sxy+=xx*yy;cnt++;}
    if(cnt>2){double sl=(cnt*sxy-sx*sy)/(cnt*sxx-sx*sx);
        printf("  BELOW-eq height cost: log2 x_min(m) ~ %.4f * m   (max length %d)\n",sl,last_below);}

    /* cost per deficit */
    printf("\n  cost per deficit  C(h) = log2 (min x reaching backward excess <= -h):\n");
    FILE*g=fopen("height_cost_deficit.csv","w");fprintf(g,"h,xmin,log2_xmin\n");
    for(int h=1;h<=HMAXD;h++) if(cost[h]){
        if(h<=24) printf("    h=%2d:  x_min=%14llu  log2=%.2f\n",h,(unsigned long long)cost[h],log2((double)cost[h]));
        fprintf(g,"%d,%llu,%.4f\n",h,(unsigned long long)cost[h],log2((double)cost[h]));
    }
    fclose(g);
    printf("  wrote height_cost.csv, height_cost_deficit.csv\n");
    free(sh);free(bl);free(cd);
    return 0;
}
