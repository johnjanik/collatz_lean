/*
 * uniform_depth.c -- uniform per-peak depth bound over ALL peaks (SRCE §4)
 *
 * peak_ascent_tree.c verified bounded ascent-tree depth ~ 9 log2(P/2^12) for the few
 * record-root peaks.  This tests the bound UNIFORMLY: over every seed n<=X, record its
 * orbit peak P and its longest confined sub-eq run depth D, and bin the ratio
 *   ratio = D / log2(P / 2^12)
 * by peak size floor(log2 P).  The max ratio per bin is the empirical uniform bound; if it
 * stays flat (bounded by some K) across peak sizes, the per-peak depth bound holds for all
 * peaks reached by seeds <= X (a forward lower bound on the true backward depth).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o uniform_depth uniform_depth.c -lm
 * Usage:   ./uniform_depth [X]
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
#define NB 64

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    int nth=omp_get_max_threads();
    printf("uniform_depth: X=%llu threads=%d (per-peak depth/height over ALL seeds)\n",
        (unsigned long long)X,nth);
    /* per peak-size bin (floor log2 P): count, max depth, max ratio (+seed), max R_C(=D/log2 n) */
    long cnt[NB]; int maxD[NB]; double maxratio[NB]; uint64_t seedR[NB]; double maxRC[NB];
    memset(cnt,0,sizeof cnt); memset(maxD,0,sizeof maxD); memset(maxratio,0,sizeof maxratio);
    memset(seedR,0,sizeof seedR); memset(maxRC,0,sizeof maxRC);

    #pragma omp parallel
    {
        long lc[NB]; int lD[NB]; double lr[NB]; uint64_t ls[NB]; double lrc[NB];
        memset(lc,0,sizeof lc); memset(lD,0,sizeof lD); memset(lr,0,sizeof lr); memset(ls,0,sizeof ls); memset(lrc,0,sizeof lrc);
        static __thread double u[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n+=2){
            u128 x=n; int K=0; double w=0; u[0]=log2((double)n); u128 peak=n;
            while(x!=1&&K<300000){u128 t=3*x+1;int bb=0;while((t&1)==0){t>>=1;bb++;}w+=(double)bb-L3;u[K+1]=log2((double)n)-w;x=t;if(x>peak)peak=x;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<40)continue;
            double lP=log2((double)peak); int b=(int)lP; if(b<0||b>=NB)continue;
            double span=lP-12.0; if(span<1)continue;
            double ratio=best/span; double rc=best/log2((double)n);
            lc[b]++;
            if(best>lD[b])lD[b]=best;
            if(ratio>lr[b]){lr[b]=ratio;ls[b]=n;}
            if(rc>lrc[b])lrc[b]=rc;
        }
        #pragma omp critical
        { for(int b=0;b<NB;b++){ cnt[b]+=lc[b]; if(lD[b]>maxD[b])maxD[b]=lD[b];
            if(lr[b]>maxratio[b]){maxratio[b]=lr[b];seedR[b]=ls[b];}
            if(lrc[b]>maxRC[b])maxRC[b]=lrc[b]; } }
    }

    printf("\n  log2P |  #seeds     maxDepth  max D/log2(P/2^12)  max R_C(=D/log2 n)  record seed\n");
    double globalmax=0;
    for(int b=20;b<NB;b++){ if(cnt[b]<5)continue;
        if(maxratio[b]>globalmax)globalmax=maxratio[b];
        printf("   %3d  | %9ld    %5d       %7.3f             %7.3f          %llu\n",
            b,cnt[b],maxD[b],maxratio[b],maxRC[b],(unsigned long long)seedR[b]);
    }
    printf("\n  GLOBAL max depth/log2(P/2^12) over all peaks (seeds<=X) = %.3f\n",globalmax);
    printf("  (flat/bounded across peak sizes => uniform per-peak depth bound depth <= K log2 P holds;\n");
    printf("   forward sweep is a LOWER bound on the true backward ascent-tree depth.)\n");
    return 0;
}
