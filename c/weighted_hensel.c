/*
 * weighted_hensel.c — Valuation cylinders and weighted Hensel attrition
 *
 * Direction #2 (and #5, pressure) of notes_1.md. Generalizes the exact Hensel
 * attrition lemma (a run of d hard-dangerous v2=1 steps has 2-adic density
 * exactly 2^{-d}) to arbitrary valuation words.
 *
 * Odd-step valuation: b_i = v2(3 * S^{i-1}(x) + 1), where S(x)=(3x+1)/2^{v2}.
 *
 * EXACT cylinder measure (the theorem this verifies):
 *   Under Haar measure on the odd 2-adics, the b_i are i.i.d. with
 *   P(b=j) = 2^{-j} (geometric, mean 2), so the valuation cylinder
 *     R(b_1..b_m) = {x : v2(3 S^{i-1}x + 1) = b_i, i<=m}
 *   has measure EXACTLY 2^{-(b_1+...+b_m)}.  (Hensel = the all-ones word.)
 *
 * Consequences (closed form):
 *   Let S_m = b_1+...+b_m and E = S_m - m*log2(3)  (the backward excess of
 *   correction_summability). Then 2^{-E} = 3^m * 2^{-S_m}, and
 *     E_Haar[2^{-E}] = 3^m * E[2^{-b}]^m = 3^m * (1/3)^m = 1  EXACTLY,
 *   so E[ correction ratio r(tau_k) ] = k  (linear -> "marginal" growth).
 *   Pressure P(s) = s log3 - log(2^{1+s} - 1):  P(0)=P(1)=0, P<0 on (0,1).
 *   Left-tail (below-equilibrium blocks): P(S_m <= theta*m) ~ e^{-m I(theta)}
 *   with Cramer rate I(theta) for geometric(1/2); I(log2 3) ~ 0.0548.
 *
 * This program (a) verifies the exact cylinder measure / marginal / E[2^{-E}]=1
 * by enumeration of odd x in [1,2^M); (b) measures the same statistics on REAL
 * Collatz orbits n in [1,N] to test the Haar model against reality; (c) emits
 * the closed-form pressure P(s) and rate I(theta).
 *
 * Output:
 *   weighted_hensel_marginal.csv   P(b=j): model (enumerated) vs real orbits
 *   weighted_hensel_blocks.csv     P(S_m = s): model vs real, for m in {3,6,9}
 *   weighted_hensel_pressure.csv   pressure P(s) and rate I(theta)
 *   weighted_hensel_summary.csv    exactness checks, E[2^{-E}] per m
 *
 * Compile: gcc -O3 -march=native -fopenmp -o weighted_hensel weighted_hensel.c -lm
 * Usage:   ./weighted_hensel [M] [N]      (default M=26, N=10^7)
 */

#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>

static const double LOG2_3 = 1.5849625007211561815;
static const double LOG3   = 1.0986122886681098;
static const double LN2    = 0.6931471805599453;

#define BMAX   48          /* max valuation index tracked */
#define SMAX   400         /* max block-sum tracked */
static const int MS[3] = {3, 6, 9};   /* block lengths for S_m distributions */

/* Cramer rate function for geometric(1/2) valuations, left tail at mean>theta.
 * Lambda(l)=log(e^l/(2-e^l)) = l - log(2-e^l); Lambda'(l)=2/(2-e^l).
 * I(theta)=sup_l (l*theta - Lambda(l)); solve Lambda'(l)=theta. */
static double cramer_I(double theta){
    if(theta<=1.0 || theta>=2.0) {           /* support: mean 2, b>=1 */
        if(theta<=1.0) return INFINITY;       /* below min possible average 1 */
        return 0.0;
    }
    double el = 2.0 - 2.0/theta;              /* e^l from Lambda'(l)=theta */
    double l = log(el);
    double Lambda = l - log(2.0 - el);
    return l*theta - Lambda;
}

int main(int argc,char**argv){
    int M = (argc>1)? atoi(argv[1]) : 26;
    uint64_t N = (argc>2)? strtoull(argv[2],NULL,10) : 10000000ULL;
    int nth = omp_get_max_threads();
    printf("weighted_hensel: M=%d (enumerate odd x<2^%d=%llu), N=%llu real orbits, threads=%d\n",
           M, M, 1ULL<<M, (unsigned long long)N, nth);

    /* ---------------- Part A: 2-adic Haar enumeration ----------------------- */
    /* cntb1: unbiased FIRST-valuation marginal (b_1, always reliable).
     * word3: counts of length-3 words (b1,b2,b3) in 1..7 -> cylinder-measure check.
     * hsm/mean2E: per-m S_m left-tail histogram + sum of 3^m 2^{-S_m}. */
    int64_t *cntb1 = calloc(BMAX+1,sizeof(int64_t));
    int64_t *word3 = calloc(343,sizeof(int64_t));
    int64_t (*hsm)[SMAX+1] = calloc(3, sizeof(*hsm));
    int64_t cm[3]={0,0,0}; double mean2E[3]={0,0,0};

    #pragma omp parallel
    {
        int64_t *lcntb1=calloc(BMAX+1,sizeof(int64_t));
        int64_t *lword3=calloc(343,sizeof(int64_t));
        int64_t (*lh)[SMAX+1]=calloc(3,sizeof(*lh));
        int64_t lcm[3]={0,0,0}; double lm2[3]={0,0,0};
        #pragma omp for schedule(static)
        for(uint64_t x0=1; x0 < (1ULL<<M); x0+=2){
            uint64_t x=x0; int cumbits=0; int Sm=0; int step=0; int mi=0;
            int w[3]={0,0,0};
            while(1){
                uint64_t t=3*x+1; int b=__builtin_ctzll(t);
                if(cumbits + b + 1 > M) break;       /* precision exhausted */
                cumbits += b; Sm += b; step++;
                if(step==1 && b<=BMAX) lcntb1[b]++;   /* unbiased first-valuation marginal */
                if(step<=3) w[step-1]=b;
                while(mi<3 && step==MS[mi]){
                    if(Sm<=SMAX) lh[mi][Sm]++;
                    lcm[mi]++; lm2[mi] += exp((double)MS[mi]*LOG3 - (double)Sm*LN2);
                    mi++;
                }
                x = t >> b;
                if(mi>=3) break;
                if(step>200) break;
            }
            /* record the length-3 word if all three valuations are in 1..7 and reliable */
            if(step>=3 && w[0]>=1&&w[0]<=7 && w[1]>=1&&w[1]<=7 && w[2]>=1&&w[2]<=7)
                lword3[(w[0]-1)*49+(w[1]-1)*7+(w[2]-1)]++;
        }
        #pragma omp critical
        {
            for(int j=0;j<=BMAX;j++) cntb1[j]+=lcntb1[j];
            for(int i=0;i<343;i++) word3[i]+=lword3[i];
            for(int i=0;i<3;i++){ for(int s=0;s<=SMAX;s++) hsm[i][s]+=lh[i][s]; cm[i]+=lcm[i]; mean2E[i]+=lm2[i]; }
        }
        free(lcntb1); free(lword3); free(lh);
    }
    int64_t totb1=0; for(int j=0;j<=BMAX;j++) totb1+=cntb1[j];
    /* cylinder-measure check: word count / Nodd  vs  2^{-(b1+b2+b3)} */
    double Nodd=(double)(1ULL<<(M-1));
    double word_maxdev=0; int64_t word_checked=0;
    for(int a=1;a<=7;a++)for(int bb=1;bb<=7;bb++)for(int c=1;c<=7;c++){
        int64_t cnt=word3[(a-1)*49+(bb-1)*7+(c-1)];
        if(cnt<1000) continue;                       /* enough samples */
        double emp=(double)cnt/Nodd, thy=exp2(-(double)(a+bb+c));
        double d=fabs(emp-thy)/thy; if(d>word_maxdev)word_maxdev=d; word_checked++;
    }

    /* ---------------- Part B: real Collatz orbits --------------------------- */
    int64_t *cntb_r = calloc(BMAX+1,sizeof(int64_t));
    int64_t (*hsm_r)[SMAX+1] = calloc(3, sizeof(*hsm_r));
    int64_t cm_r[3]={0,0,0};
    #pragma omp parallel
    {
        int64_t *lcntb=calloc(BMAX+1,sizeof(int64_t));
        int64_t (*lh)[SMAX+1]=calloc(3,sizeof(*lh));
        int64_t lcm[3]={0,0,0};
        int bbuf[16];
        #pragma omp for schedule(static)
        for(uint64_t n=1;n<=N;n++){
            /* take the FIRST up-to-9 valuations of n (deep bulk for large n; unbiased,
             * no absorbing-tail contamination since we never reach the small-number suffix). */
            unsigned __int128 x=n; int len=0;
            while((x&1u)==0) x>>=1;
            while(x!=1 && len<9){
                unsigned __int128 t=3*x+1; int b=0; while((t&1u)==0){t>>=1;b++;}
                if(b<=BMAX) lcntb[b]++;
                bbuf[len++]=b; x=t;
            }
            for(int i=0;i<3;i++){ int m=MS[i];
                if(len>=m){ int s=0; for(int j=0;j<m;j++)s+=bbuf[j];
                    if(s<=SMAX) lh[i][s]++; lcm[i]++; }
            }
        }
        #pragma omp critical
        { for(int j=0;j<=BMAX;j++) cntb_r[j]+=lcntb[j];
          for(int i=0;i<3;i++){ for(int s=0;s<=SMAX;s++) hsm_r[i][s]+=lh[i][s]; cm_r[i]+=lcm[i]; } }
        free(lcntb); free(lh);
    }
    int64_t totb_r=0; for(int j=0;j<=BMAX;j++) totb_r+=cntb_r[j];

    /* ---------------- output ------------------------------------------------ */
    FILE *f;
    f=fopen("weighted_hensel_marginal.csv","w");
    fprintf(f,"b,model_2^-b,enum_b1_P,real_P\n");
    double real_maxdev=0;
    for(int j=1;j<=20;j++){
        double pm=exp2(-(double)j), pe=totb1? (double)cntb1[j]/totb1:0, pr=totb_r? (double)cntb_r[j]/totb_r:0;
        if(cntb_r[j] && j<=12) { double d=fabs(pr-pm)/pm; if(d>real_maxdev)real_maxdev=d; }
        fprintf(f,"%d,%.10f,%.10f,%.10f\n",j,pm,pe,pr);
    }
    fclose(f);

    f=fopen("weighted_hensel_blocks.csv","w");
    fprintf(f,"m,s,enum_P,real_P,theta_m\n");
    for(int i=0;i<3;i++){ int m=MS[i];
        for(int s=m;s<=SMAX;s++){
            if(!hsm[i][s] && !hsm_r[i][s]) continue;
            double pe=cm[i]? (double)hsm[i][s]/cm[i]:0, pr=cm_r[i]? (double)hsm_r[i][s]/cm_r[i]:0;
            fprintf(f,"%d,%d,%.8e,%.8e,%.3f\n",m,s,pe,pr,m*LOG2_3);
        }
    }
    fclose(f);

    f=fopen("weighted_hensel_pressure.csv","w");
    fprintf(f,"s,pressure_P,note\n");
    for(double s=0; s<=2.0001; s+=0.05){
        double P = s*LOG3 - log(pow(2.0,1.0+s)-1.0);
        fprintf(f,"%.3f,%.6f,%s\n",s,P, (fabs(s)<1e-9||fabs(s-1.0)<1e-9)?"zero":"");
    }
    fprintf(f,"# theta,I(theta) (Cramer rate, left tail of S_m/m)\n");
    for(double th=1.05; th<=1.95001; th+=0.05)
        fprintf(f,"#%.3f,%.6f\n",th,cramer_I(th));
    fclose(f);

    f=fopen("weighted_hensel_summary.csv","w");
    fprintf(f,"quantity,value\n");
    fprintf(f,"cylinder_word3_max_reldev,%.3e\n",word_maxdev);
    fprintf(f,"cylinder_words_checked,%lld\n",(long long)word_checked);
    fprintf(f,"real_marginal_max_reldev,%.3e\n",real_maxdev);
    for(int i=0;i<3;i++) fprintf(f,"mean_2^-E_m%d,%.10f\n",MS[i], cm[i]? mean2E[i]/cm[i]:0);
    fprintf(f,"I_log2_3,%.6f\n",cramer_I(LOG2_3));
    fprintf(f,"P_pressure_at_1,%.3e\n", 1.0*LOG3 - log(pow(2.0,2.0)-1.0));
    fclose(f);

    printf("  Part A (Haar enumeration): %lld first-valuations sampled\n",(long long)totb1);
    printf("  cylinder measure: word3 max rel-dev from 2^{-(b1+b2+b3)} = %.3e (%lld words)\n",
           word_maxdev,(long long)word_checked);
    printf("  E[2^{-E}] per block:  m=3: %.8f   m=6: %.8f   m=9: %.8f   (theory = 1)\n",
           cm[0]?mean2E[0]/cm[0]:0, cm[1]?mean2E[1]/cm[1]:0, cm[2]?mean2E[2]/cm[2]:0);
    printf("  Cramer rate I(log2 3) = %.6f  (below-equilibrium block measure ~ e^{-I m})\n", cramer_I(LOG2_3));
    printf("  pressure P(0)=%.2e  P(1)=%.2e  (critical: both zero)\n",
           0.0, 1.0*LOG3 - log(3.0));
    /* quick real-orbit marginal check */
    printf("  Part B (real orbits): P(b=1)=%.5f (theory .5)  P(b=2)=%.5f (.25)  E[b]=%.4f (2)\n",
           totb_r?(double)cntb_r[1]/totb_r:0, totb_r?(double)cntb_r[2]/totb_r:0,
           ({ double s=0; for(int j=1;j<=BMAX;j++) s+=(double)j*cntb_r[j]; totb_r? s/totb_r:0; }));
    printf("  wrote weighted_hensel_{marginal,blocks,pressure,summary}.csv\n");

    free(cntb1); free(word3); free(hsm); free(cntb_r); free(hsm_r);
    return 0;
}
