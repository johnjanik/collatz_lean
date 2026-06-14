/*
 * bridge_phase.c -- the Archimedean x2,x3 phase, the surviving BLMV bridge (pvt_13)
 *
 * The p-adic cylinder scenery is ultrametric (nested-or-disjoint, no near-overlaps), so
 * the Hochman overlap mechanism cannot live there.  The only place a x2,x3 / fractal
 * rigidity theorem can bite is the ARCHIMEDEAN phase pvt_13 names:
 *     theta_m = D_m log2 2 - m log2 3  (mod 1)  =  -delta_m  (mod 1),
 * the angle of 2^{D_m}/3^m on the circle.  BLMV's effective Rudolph-Johnson needs a
 * finite-scale entropy lower bound on the empirical measure mu_M = (1/M) sum delta_theta.
 * Here we measure, along maximal sub-equilibrium ascents:
 *   - the binned entropy (bits) of frac(delta_m) at several bin scales,
 *   - the L-infinity discrepancy from uniform,
 * to see whether the Archimedean phase equidistributes (favorable, BLMV side) or
 * concentrates (a structured obstruction).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o bridge_phase bridge_phase.c -lm
 * Usage:   ./bridge_phase [X]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
static const double L3=1.5849625007211561815;
#define UF 12.0
#define CC 2.0
#define NB 256          /* finest bin count for the circle */

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("bridge_phase: X=%llu threads=%d (Archimedean phase frac(delta_m) on sub-eq ascents)\n",
        (unsigned long long)X,nth);
    int64_t bins[NB]; for(int i=0;i<NB;i++)bins[i]=0;

    #pragma omp parallel
    {
        int64_t lb[NB]; for(int i=0;i<NB;i++)lb[i]=0;
        static __thread int b[300000]; static __thread double u[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; u[0]=log2((double)s);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=log2((double)s)-w;x=t;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<80)continue;
            int pk=bi; for(int t=bi;t<=bj;t++)if(u[t]>u[pk])pk=t;
            /* delta_m relative to ascent start = log2(x_m/x_bi) ; phase = frac(delta_m) */
            double D=0;
            for(int t=bi;t<pk;t++){ /* accumulate D_m = sum b up to t-bi */
                double delta=(double)(t-bi)*L3 - D;     /* = m log2 3 - D_m  */
                double fr=delta-floor(delta); int k=(int)(fr*NB); if(k<0)k=0; if(k>=NB)k=NB-1; lb[k]++;
                D+=b[t];
            }
        }
        #pragma omp critical
        { for(int i=0;i<NB;i++)bins[i]+=lb[i]; }
    }

    int64_t tot=0; for(int i=0;i<NB;i++)tot+=bins[i];
    printf("  samples: %lld\n",(long long)tot);
    /* entropy + discrepancy at several bin scales (aggregate the NB bins) */
    printf("\n  scale(bins)   entropy(bits)   max(bits)   deficit   Linf-discrepancy\n");
    for(int B=8;B<=NB;B*=2){
        double H=0,maxd=0; int per=NB/B;
        for(int g=0;g<B;g++){int64_t c=0;for(int j=0;j<per;j++)c+=bins[g*per+j];
            double p=(double)c/tot; if(p>0)H-=p*log2(p); double d=fabs(p-1.0/B); if(d>maxd)maxd=d; }
        printf("   %4d          %.4f         %.4f     %.4f     %.4f\n",B,H,log2((double)B),log2((double)B)-H,maxd);
    }
    printf("\n  entropy ~ max (deficit ~0) and small discrepancy => Archimedean phase EQUIDISTRIBUTES\n");
    printf("  (favorable BLMV side: a finite-scale entropy lower bound holds; the obstruction is\n");
    printf("   not a concentrated phase). A large deficit would mean a structured (Baker) phase.\n");
    return 0;
}
