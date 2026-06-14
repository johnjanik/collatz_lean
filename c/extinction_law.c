/*
 * extinction_law.c -- record process & extreme-value law for confinement depth (pvt_19)
 *
 * PVT == Stabilized Residue Extinction: every fixed odd x0's confined run is finite.
 * pvt_19 asks the QUANTITATIVE form: is T_C(x0)/log2(x0) bounded, and is extinction the
 * generic extreme-value behaviour of a geometric-tailed survival process?
 *
 * Model: confined-run length T_C has survival Pr(T>=t) ~ rho^t.  Among ~2^k seeds in the
 * dyadic shell [2^k,2^{k+1}) the record is T_max(k) ~ (ln2/-ln rho) k, so
 *   R_max = T_max/k -> ln2/(-ln rho)   (a BOUNDED extreme-value constant).
 * We measure, per shell: max/mean/99.9% of R_C = T_C/log2(x0), the record seed; globally
 * the survival tail (fit rho); and the death cause (height-floor breach vs regime exit).
 *
 * If max R_C stays bounded across shells and equals ln2/(-ln rho) from the bulk tail, the
 * quantitative conjecture is credible and extinction is identified as generic extreme value.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o extinction_law extinction_law.c -lm
 * Usage:   ./extinction_law [X]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned __int128 u128;
static const double L3=1.5849625007211561815;
#define UF 12.0
#define CC 2.0
#define KMAX 30
#define TMAX 400

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("extinction_law: X=%llu threads=%d (confinement depth record process, odd starts)\n",
        (unsigned long long)X,nth);

    double Rmax[KMAX]; int Tmax[KMAX]; uint64_t seed[KMAX]; double Rsum[KMAX]; long Nsh[KMAX];
    long survhist[TMAX];                 /* global: #{x0: T_C = t} */
    long death_floor=0, death_regime=0;  /* death cause of the longest run */
    for(int k=0;k<KMAX;k++){Rmax[k]=0;Tmax[k]=0;seed[k]=0;Rsum[k]=0;Nsh[k]=0;}
    memset(survhist,0,sizeof survhist);

    #pragma omp parallel
    {
        double lRmax[KMAX]; int lTmax[KMAX]; uint64_t lseed[KMAX]; double lRsum[KMAX]; long lNsh[KMAX];
        long lsh[TMAX]; long ldf=0,ldr=0;
        for(int k=0;k<KMAX;k++){lRmax[k]=0;lTmax[k]=0;lseed[k]=0;lRsum[k]=0;lNsh[k]=0;}
        memset(lsh,0,sizeof lsh);
        static __thread int b[300000]; static __thread double u[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n+=2){
            u128 x=n; int K=0; double w=0; u[0]=log2((double)n);
            while(x!=1&&K<300000){u128 t=3*x+1;int bb=0;while((t&1)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=log2((double)n)-w;x=t;K++;}
            /* longest confined high-regime run [bi,bj): u>=UF and u-u[bi]>=-CC */
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<1)continue;
            int kk=(int)log2((double)n); if(kk<1)kk=1; if(kk>=KMAX)kk=KMAX-1;
            double lx=log2((double)n); double R=best/lx;
            lNsh[kk]++; lRsum[kk]+=R;
            if(best<TMAX)lsh[best]++;
            if(best>lTmax[kk]){lTmax[kk]=best;}
            if(R>lRmax[kk]){lRmax[kk]=R;lseed[kk]=n;}
            /* death cause of THIS run (only tally for substantial runs) */
            if(best>=40 && bj<=K){
                if(u[bj]<UF) ldr++; else ldf++;   /* regime exit vs floor breach */
            }
        }
        #pragma omp critical
        {
            for(int k=0;k<KMAX;k++){ Rsum[k]+=lRsum[k]; Nsh[k]+=lNsh[k]; if(lTmax[k]>Tmax[k])Tmax[k]=lTmax[k];
                if(lRmax[k]>Rmax[k]){Rmax[k]=lRmax[k];seed[k]=lseed[k];} }
            for(int t=0;t<TMAX;t++)survhist[t]+=lsh[t];
            death_floor+=ldf; death_regime+=ldr;
        }
    }

    /* survival tail + rho fit */
    long tot=0; for(int t=0;t<TMAX;t++)tot+=survhist[t];
    printf("\n== survival law Pr(T_C >= t) ==\n  t    Pr(T>=t)      log2 Pr\n");
    long cum=tot; double p60=0,p160=0;
    for(int t=0;t<TMAX;t++){ if(t>0)cum-=survhist[t-1]; if(t%20==0&&cum>0){double p=(double)cum/tot;
        printf("  %3d   %.3e    %.3f\n",t,p,log2(p));
        if(t==60)p60=log2(p); if(t==160)p160=log2(p); } }
    double slope = (p60&&p160)? (p160-p60)/100.0 : 0;   /* log2(rho) per step (negative) */
    double rho = pow(2.0,slope);
    double evconst = (slope!=0)? 1.0/(-slope) : 0;    /* ln2/(-ln rho) = 1/(-log2 rho) */
    printf("  fitted geometric tail (t in [60,180]): rho = %.4f (log2 rho = %.4f per step)\n",rho,slope);
    printf("  extreme-value constant  ln2/(-ln rho) = 1/(-log2 rho) = %.3f  (predicted max R_C)\n",evconst);

    printf("\n== dyadic-shell record process R_C = T_C/log2(x0) ==\n");
    printf("  shell k   N seeds    mean R_C   max R_C   record T   record seed\n");
    for(int k=5;k<KMAX;k++) if(Nsh[k]>100)
        printf("  %4d   %10ld    %.3f      %.3f     %4d     %llu\n",
            k,Nsh[k],Rsum[k]/Nsh[k],Rmax[k],Tmax[k],(unsigned long long)seed[k]);

    printf("\n== death cause of confined runs (len>=40) ==\n");
    long dt=death_floor+death_regime;
    printf("  height-floor breach (orbit descends below start-C): %.4f\n",dt?(double)death_floor/dt:0);
    printf("  high-regime exit (orbit falls below 2^12):          %.4f\n",dt?(double)death_regime/dt:0);
    printf("\n  If max R_C is bounded across shells and ~ ln2/(-ln rho), extinction is GENERIC\n");
    printf("  extreme value of a geometric-tailed survival process => quantitative conjecture credible.\n");
    return 0;
}
