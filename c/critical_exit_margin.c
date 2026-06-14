/*
 * critical_exit_margin.c — exit inequality & chaining mechanism (notes_12 #3,#4)
 *
 * For each orbit, decompose into excursions above the running minimum (high-regime
 * floor v >= 2^UFLOOR).  An excursion from floor v with peak height h is
 * A-critical for A >= amin := v - h.  Take the two deepest (smallest amin)
 * excursions: (amin1,v1) and (amin2,v2).
 *
 *  #4 exit inequality: conditioned on a critical FIRST excursion (amin1 <= A1),
 *     the next excursion clears its floor-squared by margin amin2.  Report the
 *     distribution and minimum of amin2 (the deterministic exit margin c with
 *     B_future(x_exit) <= log2 x_exit - c).
 *  #3 chaining mechanism: for orbits with two A_c-critical excursions, is an
 *     excursion floor v ALL-ONES-LIKE (v ≡ -1 mod 2^t, large t = trailing ones)?
 *     i.e. does chaining require landing on a fresh hard-run seed?
 *
 * Compile: gcc -O3 -march=native -fopenmp -o critical_exit_margin critical_exit_margin.c -lm
 * Usage:   ./critical_exit_margin [X]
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
#define UFLOOR 12.0
#define MARGINBINS 40   /* amin2 histogram, 0..20 step 0.5 */
#define CHCAP 200000

typedef struct { uint64_t n; float amin1,amin2,v1,v2; uint64_t fv1,fv2; int t1,t2; } chain_t;

typedef struct {
    int64_t marg[2][MARGINBINS];   /* [0]=cond amin1<=2, [1]=cond amin1<=6 ; hist of amin2 */
    double minamin2; uint64_t minn; float minv1,minv2; uint64_t minfv1,minfv2; int mint1,mint2; float minamin1;
    chain_t *CH; int nch;
} acc_t;

static inline int trailing_ones(uint64_t v){ int t=0; uint64_t w=v+1; if(w==0)return 64; while((w&1u)==0){w>>=1;t++;} return t; }

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    int nth=omp_get_max_threads();
    printf("critical_exit_margin: X=%llu threads=%d UFLOOR=2^%.0f\n",(unsigned long long)X,nth,UFLOOR);
    acc_t *A=calloc(nth,sizeof(acc_t));
    for(int t=0;t<nth;t++){A[t].minamin2=1e18; A[t].CH=malloc(sizeof(chain_t)*CHCAP);}

    #pragma omp parallel
    {
        acc_t *a=&A[omp_get_thread_num()];
        static __thread float uu[300001]; static __thread uint64_t fvbuf[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1;
            unsigned __int128 seed=x; int K=0; double w=0; uu[0]=(float)log2((double)seed); fvbuf[0]=(uint64_t)seed;
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}w+=(double)b-LOG2_3;uu[K+1]=(float)(log2((double)seed)-w);x=t; fvbuf[K+1]=(x>>0)<=(unsigned __int128)UINT64_MAX?(uint64_t)x:0; K++;}
            /* two deepest excursions: track (amin,floorval,floorlog) */
            double a1=1e18,a2=1e18; double v1=0,v2=0; uint64_t fv1=0,fv2=0;
            double runmin=uu[0],curmax=uu[0]; uint64_t curfloor=fvbuf[0]; int open=0;
            for(int t=1;t<=K;t++){
                if(uu[t]<=runmin){ if(open){ double v=runmin,h=curmax-runmin;
                        if(v>=UFLOOR){ double amin=v-h;
                            if(amin<a1){a2=a1;v2=v1;fv2=fv1; a1=amin;v1=v;fv1=curfloor;}
                            else if(amin<a2){a2=amin;v2=v;fv2=curfloor;} }
                        open=0; }
                    runmin=uu[t];curmax=uu[t];curfloor=fvbuf[t];
                } else { open=1; if(uu[t]>curmax)curmax=uu[t]; }
            }
            if(open){ double v=runmin,h=curmax-runmin; if(v>=UFLOOR){ double amin=v-h;
                if(amin<a1){a2=a1;v2=v1;fv2=fv1;a1=amin;v1=v;fv1=curfloor;} else if(amin<a2){a2=amin;v2=v;fv2=curfloor;} } }
            /* condition on critical first excursion; record amin2 margin */
            if(a1<=6.0 && a2<1e17){
                int bi=(int)(a2/0.5); if(bi<0)bi=0; if(bi>=MARGINBINS)bi=MARGINBINS-1;
                if(a1<=2.0)a->marg[0][bi]++;
                a->marg[1][bi]++;
                if(a2<a->minamin2){a->minamin2=a2;a->minn=n;a->minv1=v1;a->minv2=v2;a->minfv1=fv1;a->minfv2=fv2;a->minamin1=a1;a->mint1=trailing_ones(fv1);a->mint2=trailing_ones(fv2);}
                /* store chainers: both excursions A_c-critical (a2<=8) */
                if(a2<=8.0 && a->nch<CHCAP){ chain_t*c=&a->CH[a->nch++]; c->n=n;c->amin1=a1;c->amin2=a2;c->v1=v1;c->v2=v2;c->fv1=fv1;c->fv2=fv2;c->t1=trailing_ones(fv1);c->t2=trailing_ones(fv2);}
            }
        }
    }
    /* merge */
    acc_t g; memset(&g,0,sizeof g); g.minamin2=1e18;
    for(int t=0;t<nth;t++){acc_t*a=&A[t];
        for(int c=0;c<2;c++)for(int b=0;b<MARGINBINS;b++)g.marg[c][b]+=a->marg[c][b];
        if(a->minamin2<g.minamin2){g.minamin2=a->minamin2;g.minn=a->minn;g.minv1=a->minv1;g.minv2=a->minv2;g.minfv1=a->minfv1;g.minfv2=a->minfv2;g.minamin1=a->minamin1;g.mint1=a->mint1;g.mint2=a->mint2;}
    }

    printf("\n#4 exit margin: conditioned on a critical first excursion, distribution of amin2\n");
    printf("   (= how far the NEXT excursion sits below its floor-squared = exit inequality margin)\n");
    printf("   amin2 bin   N(amin1<=2)   N(amin1<=6)\n");
    for(int b=0;b<MARGINBINS;b++){ if(g.marg[0][b]==0&&g.marg[1][b]==0)continue; if(b*0.5>16)break;
        printf("   [%4.1f,%4.1f)   %10lld   %10lld\n",b*0.5,b*0.5+0.5,(long long)g.marg[0][b],(long long)g.marg[1][b]); }
    printf("   => min amin2 over all critical orbits = %.4f  (the exit margin c):\n",g.minamin2);
    printf("      orbit n=%llu  amin1=%.4f (floor=%llu, trailing_ones=%d)  amin2=%.4f (floor=%llu, trailing_ones=%d)\n",
        (unsigned long long)g.minn,g.minamin1,(unsigned long long)g.minfv1,g.mint1,g.minamin2,(unsigned long long)g.minfv2,g.mint2);
    printf("   So no orbit in [1,X] has two excursions both clearing floor^2/2^c for c<%.3f:\n",g.minamin2);
    printf("   B_future(x_exit) <= log2 x_exit - %.3f  holds (empirical exit inequality).\n",g.minamin2);

    /* chaining mechanism: among chainers (amin2<=8), are excursion floors all-ones-like? */
    int totch=0; for(int t=0;t<nth;t++)totch+=A[t].nch;
    int64_t hi_t=0,tot=0; int maxt=0;
    for(int t=0;t<nth;t++)for(int i=0;i<A[t].nch;i++){ chain_t*c=&A[t].CH[i]; tot++;
        int mt=c->t1>c->t2?c->t1:c->t2; if(mt>maxt)maxt=mt; if(mt>=8)hi_t++; }
    printf("\n#3 chaining mechanism: chainers (two excursions with amin2<=8): %d\n",totch);
    printf("   fraction with an excursion floor having >=8 trailing ones (all-ones hard-run seed): %.1f%%  (max trailing ones=%d)\n",
        tot?100.0*hi_t/tot:0,maxt);
    printf("   sample chainers (n; amin1,floor1,t-ones1; amin2,floor2,t-ones2):\n");
    {int shown=0; for(int t=0;t<nth&&shown<10;t++)for(int i=0;i<A[t].nch&&shown<10;i++){ chain_t*c=&A[t].CH[i];
        if(c->amin2<=7.0){ printf("   %10llu  (%.3f, %llu, %d)  (%.3f, %llu, %d)\n",
            (unsigned long long)c->n,c->amin1,(unsigned long long)c->fv1,c->t1,c->amin2,(unsigned long long)c->fv2,c->t2); shown++; } }}
    for(int t=0;t<nth;t++)free(A[t].CH); free(A);
    return 0;
}
