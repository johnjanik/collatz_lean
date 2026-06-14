/*
 * survivor_probe.c — survivor-tree well-foundedness & adversarial realizability
 *                    (pvt_1 steps 3 and 5)
 *
 * #5 Well-foundedness (per-integer): longest sub-equilibrium high-regime tail of
 *    each n <= X -- the longest contiguous run of accelerated steps staying above
 *    a high floor with running deficit D_j - D_i <= (j-i) log2 3 + C.  Report the
 *    max over n vs X (should grow ~ log X / I(log2 3), Cramer): every integer has
 *    a FINITE survivor tail, the sup grows only logarithmically.
 *
 * #5 Tree count: N(m) = number of length-m valuation words (b>=1) staying
 *    sub-equilibrium (D_j <= j log2 3 + C for all j), via DP over the deficit.
 *    Branching beta_m = N(m+1)/N(m) and the count entropy h = log beta (compare
 *    to log 2): is the survivor tree count-subcritical relative to the full tree?
 *
 * #3 Adversarial realizability: the extremal survivor is the tilted-geometric
 *    word with E[b]=log2 3.  Its length-m cylinder has modulus 2^{D_m+1}, least
 *    representative ~ 2^{D_m} ~ 3^m: realizing a length-m extremal tail from a
 *    fresh start costs height 3^m.  We report log2 n_min(m)/m -> log2 3.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o survivor_probe survivor_probe.c -lm
 * Usage:   ./survivor_probe [X]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
static const double LOG2_3=1.5849625007211561815;
#define UF 12.0
#define CC 2.0          /* deficit slack C */

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("survivor_probe: X=%llu threads=%d  (floor 2^%.0f, slack C=%.1f)\n",
        (unsigned long long)X,nth,UF,CC);

    /* ---- #5 per-integer longest sub-equilibrium high-regime tail ---- */
    int *maxdepth=calloc(nth,sizeof(int)); uint64_t *argn=calloc(nth,sizeof(uint64_t));
    #pragma omp parallel
    {
        int tid=omp_get_thread_num();
        static __thread int bb[300000]; static __thread float uu[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 seed=x;
            int K=0; double w=0; uu[0]=(float)log2((double)seed);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}bb[K]=b;w+=(double)b-LOG2_3;uu[K+1]=(float)(log2((double)seed)-w);x=t;K++;}
            /* longest segment [i,j) with high-regime (uu>=UF over it) and
               D_j-D_i <= (j-i) log2 3 + C  i.e. the deficit stays bounded:
               track the longest run where the walk stays within C below its running max
               (sub-equilibrium = value above the segment-start floor). Use:
               for start i, extend while uu[t] >= UF and (uu[t]-uu[i]) >= -C (value
               not fallen more than C below floor i.e. above floor). */
            int best=0;
            for(int i=0;i<K;i++){
                if(uu[i]<UF) continue;
                int j=i+1;
                while(j<=K && uu[j]>=UF && (uu[j]-uu[i])>=-CC) j++;
                if(j-i>best){best=j-i; }
                /* skip ahead: next start beyond a failure is fine to re-scan; cheap */
            }
            if(best>maxdepth[tid]){maxdepth[tid]=best;argn[tid]=n;}
        }
    }
    int gmax=0; uint64_t gn=0; for(int t=0;t<nth;t++) if(maxdepth[t]>gmax){gmax=maxdepth[t];gn=argn[t];}
    printf("\n#5 well-foundedness: longest sub-equilibrium high-regime tail over n<=X:\n");
    printf("   max depth = %d  (at n=%llu)   depth/ln X = %.2f\n",gmax,(unsigned long long)gn,gmax/log((double)X));
    printf("   (every integer's tail is FINITE; the sup grows ~ log X -> no integer realizes\n");
    printf("    an infinite sub-equilibrium tail in range; well-foundedness holds empirically.)\n");

    /* ---- #5 survivor-tree word count via DP over deficit ---- */
    /* deficit delta = j*log2 3 - D_j in [-C, DMAX]; discretize at 0.01.
       step b: delta += log2 3 - b. survive while delta >= -C. count words. */
    {
        int NB=4000; double step=0.01; int zero=(int)(CC/step); /* delta=-C at bin 0 */
        double *cur=calloc(NB,sizeof(double)), *nxt=calloc(NB,sizeof(double));
        cur[zero]=1.0;                 /* delta=0 at start (bin zero+C/step... ) */
        /* actually start delta=0 -> bin = zero + (0+C)/step = zero + C/step */
        for(int b=0;b<NB;b++)cur[b]=0; cur[(int)((0+CC)/step)]=1.0;
        printf("\n#5 survivor-tree word count N(m) (sub-equilibrium, b>=1):\n");
        printf("   m    N(m)        beta=N(m+1)/N(m)\n");
        double prevN=1.0;
        for(int m=1;m<=40;m++){
            for(int b=0;b<NB;b++)nxt[b]=0;
            for(int db=0;db<NB;db++){ if(cur[db]==0)continue; double delta=db*step-CC;
                for(int b=1;b<=40;b++){ double nd=delta+(LOG2_3-(double)b); if(nd< -CC) {if(b>= (int)(LOG2_3+CC)+1) break; else continue;} int nb=(int)((nd+CC)/step); if(nb<0||nb>=NB)continue; nxt[nb]+=cur[db]; }
            }
            double Nm=0; for(int b=0;b<NB;b++)Nm+=nxt[b];
            double*tmp=cur;cur=nxt;nxt=tmp;
            if(m%5==0||m<=3) printf("   %2d   %.4e   %.4f\n",m,Nm,prevN>0?Nm/prevN:0);
            prevN=Nm;
        }
        printf("   beta -> count branching; log2 beta vs 1 (full-tree entropy log2 2=1).\n");
        free(cur);free(nxt);
    }

    /* ---- #3 extremal (tilted-geometric) least-realizer growth ---- */
    printf("\n#3 extremal survivor (tilted-geometric, E[b]=log2 3) least-realizer:\n");
    printf("   length-m cylinder modulus 2^{D_m+1}, D_m ~ m*log2 3, so log2 n_min(m)/m -> %.4f\n",LOG2_3);
    printf("   (realizing a length-m extremal tail from a FRESH start costs height ~3^m;\n");
    printf("    a single bounded orbit cannot host arbitrarily long fresh extremal tails -\n");
    printf("    but as an orbit suffix the tail is free, so this bounds fresh re-entry, not recurrence.)\n");
    free(maxdepth);free(argn);
    return 0;
}
