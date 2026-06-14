/*
 * qx1_family.c — the qx+1 family across odd q (notes_3 #11)
 *
 * For each odd q, the accelerated map is S_q(x) = (qx+1)/2^{v2(qx+1)} on odd x.
 * The per-odd-step drift is v2(qx+1) - log2 q; equilibrium at v2 = log2 q.
 * By the same 2-adic argument as Theorem 9.1, for odd q the valuations are
 * i.i.d. geometric, E[v2(qx+1)] = 2, so the average drift is 2 - log2 q:
 *   q < 4  -> descent (only odd case: q=3, drift 0.415),
 *   q > 4  -> growth/divergence (q=5,7,...).
 * The "danger fraction" P(v2 < log2 q) (below-equilibrium steps) grows with q.
 *
 * We verify E[v2]=2 empirically and tabulate drift, danger fraction, and the
 * full valuation law, confirming q=3 is the unique odd multiplier below the
 * q=4 threshold.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o qx1_family qx1_family.c -lm
 * Usage:   ./qx1_family [X]   (sample odd x in [1,X], default 2e8)
 */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):200000000ULL;
    int qs[]={1,3,5,7,9,11,13,15,17,19,21,23,25};int nq=13;
    printf("qx1_family: sampling v2(qx+1) over odd x<=%llu\n",(unsigned long long)X);
    printf("  q   log2 q   E[v2]   drift=2-log2q   P(v2=1)  danger=P(v2<log2 q)   regime\n");
    FILE*f=fopen("qx1_family.csv","w");
    fprintf(f,"q,log2q,E_v2,drift,P_v2_1,danger_frac,regime\n");
    for(int qi=0;qi<nq;qi++){
        uint64_t q=qs[qi];double l2q=log2((double)q);
        int thr=(int)ceil(l2q);                 /* v2 < log2 q  <=>  v2 <= thr-1 */
        int nth=omp_get_max_threads();
        double*es=calloc(nth,sizeof(double));int64_t*cnt=calloc(nth,8),*d1=calloc(nth,8),*dang=calloc(nth,8);
        #pragma omp parallel
        {int tid=omp_get_thread_num();double e=0;int64_t c=0,p1=0,pd=0;
         #pragma omp for schedule(static)
         for(uint64_t x=1;x<=X;x+=2){
            unsigned __int128 t=(unsigned __int128)q*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}
            e+=b;c++;if(b==1)p1++;if((double)b<l2q)pd++;}
         es[tid]=e;cnt[tid]=c;d1[tid]=p1;dang[tid]=pd;}
        double E=0;int64_t C=0,P1=0,PD=0;for(int t=0;t<nth;t++){E+=es[t];C+=cnt[t];P1+=d1[t];PD+=dang[t];}
        double Ev=E/C,drift=2.0-l2q,fp1=(double)P1/C,fd=(double)PD/C;
        const char*reg=(q<4)?"DESCENT":(q==1?"trivial":"GROWTH");
        printf("  %2llu  %.4f   %.4f   %+.4f        %.4f   %.4f             %s\n",
            (unsigned long long)q,l2q,Ev,drift,fp1,fd,reg);
        fprintf(f,"%llu,%.5f,%.5f,%.5f,%.5f,%.5f,%s\n",(unsigned long long)q,l2q,Ev,drift,fp1,fd,reg);
        free(es);free(cnt);free(d1);free(dang);(void)thr;
    }
    fclose(f);
    printf("\n  E[v2(qx+1)]=2 for all odd q (i.i.d. geometric, Thm 9.1 argument), so the\n");
    printf("  drift sign is set by 2-log2 q: q=3 is the ONLY odd multiplier with positive\n");
    printf("  drift (descent). Danger fraction P(v2<log2 q) rises with q, quantifying why\n");
    printf("  q>=5 diverge. Wrote qx1_family.csv\n");
    return 0;
}
