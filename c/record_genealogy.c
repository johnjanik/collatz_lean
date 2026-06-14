/*
 * record_genealogy.c -- are confinement-record seeds inverse-tree relatives? (pvt_22 dir B)
 *
 * The terminal Stabilized Residue Cluster Extinction Problem asks for a deterministic
 * well-foundedness theorem.  Direction B (tree well-foundedness) would use inverse-Collatz
 * recursion -- viable only if the record-confinement seeds are structurally RELATED
 * (same forward family / 3^a 2^{-b} lift relatives), not independent Gumbel extremes.
 *
 * For odd n<=X we compute T_C(n) = longest confined sub-eq run and R_C = T_C/log2 n, keep
 * the top records, then cluster them:
 *   (1) by EXACT PEAK value (orbits reaching a common peak have merged => one forward
 *       family): few distinct peaks => few families => recursive structure.
 *   (2) by 3^a 2^{-b} relation between seeds: log2(n_i/n_j) ~ a log2 3 - b for small a,b
 *       (the inverse-tree lift-family signature).
 *   (3) by valuation-word equality of the confined ascent.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o record_genealogy record_genealogy.c -lm
 * Usage:   ./record_genealogy [X]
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
#define TOPK 40

typedef struct { double R; int T; uint64_t n; double lpeak; } rec;

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    int nth=omp_get_max_threads();
    printf("record_genealogy: X=%llu threads=%d (confinement-record seeds & their families)\n",
        (unsigned long long)X,nth);
    rec top[TOPK]; for(int i=0;i<TOPK;i++){top[i].R=0;top[i].T=0;top[i].n=0;top[i].lpeak=0;}

    #pragma omp parallel
    {
        rec lt[TOPK]; for(int i=0;i<TOPK;i++){lt[i].R=0;lt[i].T=0;lt[i].n=0;lt[i].lpeak=0;}
        static __thread double u[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n+=2){
            u128 x=n; int K=0; double w=0; u[0]=log2((double)n); double pk=u[0];
            while(x!=1&&K<300000){u128 t=3*x+1;int bb=0;while((t&1)==0){t>>=1;bb++;}w+=(double)bb-L3;u[K+1]=log2((double)n)-w;if(u[K+1]>pk)pk=u[K+1];x=t;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<60)continue;
            double R=best/log2((double)n);
            if(R>lt[TOPK-1].R){ lt[TOPK-1].R=R;lt[TOPK-1].T=best;lt[TOPK-1].n=n;lt[TOPK-1].lpeak=pk;
                for(int p=TOPK-1;p>0&&lt[p].R>lt[p-1].R;p--){rec tmp=lt[p];lt[p]=lt[p-1];lt[p-1]=tmp;} }
        }
        #pragma omp critical
        { for(int i=0;i<TOPK;i++) if(lt[i].R>top[TOPK-1].R){ top[TOPK-1]=lt[i];
            for(int p=TOPK-1;p>0&&top[p].R>top[p-1].R;p--){rec tmp=top[p];top[p]=top[p-1];top[p-1]=tmp;} } }
    }

    printf("\ntop %d confinement records (by R_C = T_C/log2 n):\n",TOPK);
    printf("  rank        n           T_C    R_C     log2(peak)\n");
    for(int i=0;i<TOPK;i++) printf("  %3d  %12llu   %4d   %.3f   %8.3f\n",
        i+1,(unsigned long long)top[i].n,top[i].T,top[i].R,top[i].lpeak);

    /* (1) cluster by exact peak (merged orbits): count distinct log2(peak) within 1e-6 */
    int fam=0; double seen[TOPK]; for(int i=0;i<TOPK;i++){ int dup=0; for(int j=0;j<fam;j++) if(fabs(top[i].lpeak-seen[j])<1e-6){dup=1;break;} if(!dup)seen[fam++]=top[i].lpeak; }
    printf("\n(1) distinct exact peaks among top %d = %d  (few => merged into few forward families)\n",TOPK,fam);

    /* (2) 3^a 2^{-b} relation: log2(n_i/n_j) ~ a log2 3 - b for |a|<=12,b */
    int related=0,pairs=0;
    for(int i=0;i<TOPK;i++)for(int j=i+1;j<TOPK;j++){ pairs++;
        double d=log2((double)top[i].n/(double)top[j].n);
        double best=1e9; for(int a=-12;a<=12;a++){ double r=d - a*L3; double b=round(r); if(fabs(r-b)<best)best=fabs(r-b); }
        if(best<0.01)related++;
    }
    printf("(2) seed pairs in a 3^a 2^{-b} lift relation (|dev|<0.01): %d of %d (%.1f%%)\n",
        related,pairs,100.0*related/pairs);

    /* (3) peak/seed ratio families: cluster by log2(peak)-log2(n) (excursion height) rounded */
    printf("(3) excursion heights log2(peak/n) of records: ");
    for(int i=0;i<8;i++)printf(" %.2f",top[i].lpeak-log2((double)top[i].n));
    printf("\n");
    printf("\n  Interpretation: few distinct peaks / high 3^a 2^{-b} relatedness => records are\n");
    printf("  inverse-tree lift families (recursive structure => direction B viable). Many distinct\n");
    printf("  peaks / low relatedness => independent Gumbel extremes (no recursive handle).\n");
    return 0;
}
