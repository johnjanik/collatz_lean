/*
 * zero_lift.c — zero-lift compensation probe (pvt_4 attack, tests 3,4,5)
 *
 * Lift digit k_m = bits [D_m+1, D_m+b_m] of x0.  k_m=0 <=> the valuation b_m is
 * determined by the base residue r_m alone (no fresh high bits), i.e. the orbit is
 * "stabilizing".  The pvt_4 attack asks whether a zero-lift tail can stay
 * sub-equilibrium.  Decisive statistics, conditioned on sub-equilibrium survival:
 *
 *  #4 conditional valuation: E[b_m | k_m=0]  vs  E[b_m]  vs  log2 3.
 *     If E[b_m | k_m=0] > log2 3 uniformly, that is the compensation mechanism.
 *  #5 zero-lift correlation: Pr(k_{m+1}=0 | k_m=0)  vs  Pr(k_{m+1}=0).
 *     Negative correlation would obstruct an infinite zero-lift run.
 *  #3 longest zero-lift sub-equilibrium suffix per orbit, vs log X.
 *
 * Sampling: odd x0 < 2^N (Haar), orbit run while sub-equilibrium and bits available.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o zero_lift zero_lift.c -lm
 * Usage:   ./zero_lift [N] [C]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <omp.h>
static const double L3=1.5849625007211561815;

int main(int argc,char**argv){
    int N=(argc>1)?atoi(argv[1]):30;
    double C=(argc>2)?atof(argv[2]):2.0;
    uint64_t TOP=1ULL<<N;
    printf("zero_lift: odd x0 < 2^%d, sub-equilibrium slack C=%.1f, threads=%d\n",
        N,C,omp_get_max_threads());

    /* accumulators */
    int64_t nk0=0; double sumb_k0=0;          /* E[b | k=0] */
    int64_t nall=0; double sumb_all=0;        /* E[b | survival] */
    int64_t n_k0_pair=0, k1_given_k0=0;       /* Pr(k_{m+1}=0 | k_m=0) */
    int64_t n_pair=0, k1=0;                    /* Pr(k_{m+1}=0) */
    int maxsuf=0; uint64_t argn=0;

    #pragma omp parallel
    {
        int64_t lnk0=0,lnall=0,ln_k0_pair=0,lk1_given_k0=0,ln_pair=0,lk1=0; double lsb_k0=0,lsb_all=0;
        int lmaxsuf=0; uint64_t largn=0;
        #pragma omp for schedule(dynamic,1000000)
        for(uint64_t x0=1;x0<TOP;x0+=2){
            unsigned __int128 x=x0; int D=0; int prevk=-1; int suf=0;
            for(int m=0;m<N-6;m++){
                unsigned __int128 t=3*x+1; int b=0; while((t&1u)==0){t>>=1;b++;}
                if((double)D > (double)m*L3 + C) break;       /* survival */
                if(D+b >= N) break;                            /* bits exhausted */
                int km = ((x0 >> (D+1)) & ((1ULL<<b)-1)) ? 1 : 0;   /* k_m != 0 ? */
                int kz = (km==0);
                /* #4 */
                lnall++; lsb_all += b;
                if(kz){ lnk0++; lsb_k0 += b; }
                /* #5 correlation: pair (prev step's k, this step's k) */
                if(prevk>=0){ ln_pair++; if(kz)lk1++;
                    if(prevk==0){ ln_k0_pair++; if(kz)lk1_given_k0++; } }
                prevk=kz?0:1;
                /* #3 longest zero-lift suffix (consecutive kz to the current point) */
                if(kz){ suf++; if(suf>lmaxsuf){lmaxsuf=suf;largn=x0;} } else suf=0;
                D+=b; x=t; if(x==1)break;
            }
        }
        #pragma omp critical
        { nk0+=lnk0;sumb_k0+=lsb_k0;nall+=lnall;sumb_all+=lsb_all;
          n_k0_pair+=ln_k0_pair;k1_given_k0+=lk1_given_k0;n_pair+=ln_pair;k1+=lk1;
          if(lmaxsuf>maxsuf){maxsuf=lmaxsuf;argn=largn;} }
    }

    printf("\n#4 conditional valuation (sub-equilibrium survival):\n");
    printf("   E[b_m]            = %.4f\n",sumb_all/nall);
    printf("   E[b_m | k_m=0]    = %.4f   (n=%lld)\n",sumb_k0/nk0,(long long)nk0);
    printf("   log2 3            = %.4f\n",L3);
    printf("   => %s\n", sumb_k0/nk0 > L3 ? "E[b|k=0] > log2 3: zero-lift BIASES valuation UP (compensation candidate)"
                                          : "E[b|k=0] <= log2 3: NO upward valuation bias from zero lift");

    printf("\n#5 zero-lift correlation:\n");
    printf("   Pr(k_{m+1}=0)           = %.4f\n",(double)k1/n_pair);
    printf("   Pr(k_{m+1}=0 | k_m=0)   = %.4f   (n=%lld)\n",(double)k1_given_k0/n_k0_pair,(long long)n_k0_pair);
    printf("   => zero lifts are %s (ratio %.3f)\n",
        (double)k1_given_k0/n_k0_pair < (double)k1/n_pair ? "NEGATIVELY correlated (obstructs infinite run)"
        : (double)k1_given_k0/n_k0_pair > (double)k1/n_pair*1.001 ? "POSITIVELY correlated (no obstruction)"
        : "uncorrelated",
        ((double)k1_given_k0/n_k0_pair)/((double)k1/n_pair));

    printf("\n#3 longest zero-lift sub-equilibrium suffix: %d (at x0=%llu)  depth/lnX=%.2f\n",
        maxsuf,(unsigned long long)argn,maxsuf/log((double)TOP));
    return 0;
}
