/*
 * critical_transfer.c — critical-family transfer graph G_A (notes_9)
 *
 * notes_8 found P(>=2 critical excursions / orbit)=0 for A=0..5 over [1,1e9]:
 * critical excursions do not chain.  notes_9 asks the sharp follow-ups:
 *   (2) sweep A WIDELY -> the first A where P(>=2)>0 (how much slack a theorem needs);
 *   (1) count FAMILIES and EDGES, not just witnesses; statistic is P(>=2), #edges;
 *   (3) exit inequality: for each critical excursion exiting at x_exit, is
 *       B_future(x_exit) <= log2 x_exit - c_A ?
 *
 * Decompose each orbit's value profile u_t=log2(a_t) into excursions ABOVE the
 * running minimum.  A high-regime excursion (floor v=runmin >= UFLOOR) with peak
 * height h=curmax-v is critical at level A iff h >= v - A, i.e. it is critical for
 * all A >= amin := v - h.  Per orbit we track the THREE smallest amin values (and
 * their floors), giving P(>=1),P(>=2),P(>=3) as functions of A and the exact first
 * A at which any orbit chains.  Edges(A) = sum_orbits max(0, #{amin<=A} - 1).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o critical_transfer critical_transfer.c -lm
 * Usage:   ./critical_transfer [X]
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
#define AMAX 30
#define CHCAP 4000   /* per-thread store of chaining cases (best2<=CHTHRESH) */
#define CHTHRESH 12.0

typedef struct { uint64_t n; float v1,h1,v2,h2; } chain_t;

typedef struct {
    int64_t h1hist[AMAX+2];   /* histogram of ceil(best1) clamped */
    int64_t h2hist[AMAX+2];
    int64_t h3hist[AMAX+2];
    int64_t norbit;
    double minbest2; uint64_t minbest2_n;
    chain_t *CH; int nch, chover;
} acc_t;

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    int nth=omp_get_max_threads();
    printf("critical_transfer: X=%llu threads=%d UFLOOR=2^%.0f\n",(unsigned long long)X,nth,UFLOOR);
    acc_t *A=calloc(nth,sizeof(acc_t));
    for(int t=0;t<nth;t++){A[t].CH=malloc(sizeof(chain_t)*CHCAP); A[t].minbest2=1e18;}

    #pragma omp parallel
    {
        acc_t *a=&A[omp_get_thread_num()];
        static __thread float uu[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1;
            unsigned __int128 seed=x; int K=0;
            double w=0; uu[0]=(float)log2((double)seed);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}w+=(double)b-LOG2_3;uu[K+1]=(float)(log2((double)seed)-w);x=t;K++;}
            /* running-min excursion decomposition; collect three smallest amin */
            double b1=1e18,b2=1e18,b3=1e18; float v1=0,hh1=0,v2=0,hh2=0;
            double runmin=uu[0], curmax=uu[0]; int open=0;
            for(int t=1;t<=K;t++){
                if(uu[t]<=runmin){
                    if(open){ double v=runmin, h=curmax-runmin;
                        if(v>=UFLOOR){ double amin=v-h;     /* critical for A>=amin */
                            if(amin<b1){ b3=b2;b2=b1;b1=amin; v2=v1;hh2=hh1; v1=(float)v;hh1=(float)h; }
                            else if(amin<b2){ b3=b2;b2=amin; v2=(float)v;hh2=(float)h; }
                            else if(amin<b3){ b3=amin; }
                        }
                        open=0; }
                    runmin=uu[t]; curmax=uu[t];
                } else { open=1; if(uu[t]>curmax)curmax=uu[t]; }
            }
            if(open){ double v=runmin,h=curmax-runmin; if(v>=UFLOOR){ double amin=v-h;
                if(amin<b1){b3=b2;b2=b1;b1=amin;v2=v1;hh2=hh1;v1=(float)v;hh1=(float)h;}
                else if(amin<b2){b3=b2;b2=amin;v2=(float)v;hh2=(float)h;}
                else if(amin<b3)b3=amin; } }
            a->norbit++;
            /* histograms: bump bin = clamp(ceil(best), 0..AMAX+1) ; only if <=AMAX */
            if(b1<=AMAX){ int bi=(int)ceil(b1); if(bi<0)bi=0; if(bi>AMAX)bi=AMAX; a->h1hist[bi]++; }
            if(b2<=AMAX){ int bi=(int)ceil(b2); if(bi<0)bi=0; if(bi>AMAX)bi=AMAX; a->h2hist[bi]++;
                if(b2<a->minbest2){a->minbest2=b2;a->minbest2_n=n;} }
            if(b3<=AMAX){ int bi=(int)ceil(b3); if(bi<0)bi=0; if(bi>AMAX)bi=AMAX; a->h3hist[bi]++; }
            /* store chaining cases (orbits with two near-critical excursions) */
            if(b2<=CHTHRESH){ if(a->nch<CHCAP){ chain_t*c=&a->CH[a->nch++]; c->n=n; c->v1=v1;c->h1=hh1;c->v2=v2;c->h2=hh2; } else a->chover++; }
        }
    }
    /* merge */
    acc_t g; memset(&g,0,sizeof g); g.minbest2=1e18;
    for(int t=0;t<nth;t++){acc_t*a=&A[t];
        for(int i=0;i<=AMAX+1;i++){g.h1hist[i]+=a->h1hist[i];g.h2hist[i]+=a->h2hist[i];g.h3hist[i]+=a->h3hist[i];}
        g.norbit+=a->norbit; if(a->minbest2<g.minbest2){g.minbest2=a->minbest2;g.minbest2_n=a->minbest2_n;}
    }
    double N=(double)g.norbit;
    /* cumulative: P(>=1)(A)=frac with best1<=A, etc. */
    printf("\nTransfer-graph statistics by critical level A (high regime v>=2^%.0f):\n",UFLOOR);
    printf("   A    P(>=1 crit)   P(>=2 crit)   P(>=3 crit)   edges(A)~N*P(>=2)\n");
    int64_t c1=0,c2=0,c3=0;
    for(int A0=0;A0<=AMAX;A0++){ c1+=g.h1hist[A0];c2+=g.h2hist[A0];c3+=g.h3hist[A0];
        if(A0<=10 || A0%2==0 || c2>0)
        printf("  %2d   %.4e   %.4e   %.4e   %.3e\n",A0,c1/N,c2/N,c3/N,(double)c2);
    }
    printf("\n  first A with any chaining (P(>=2)>0): min best2 = %.3f at n=%llu\n",
        g.minbest2<1e17?g.minbest2:-1.0,(unsigned long long)g.minbest2_n);
    printf("  (=> for A < %.0f the critical-family transfer graph G_A is EDGELESS;\n",ceil(g.minbest2));
    printf("   no orbit in [1,X] enters the A-critical locus twice.)\n");

    /* chaining cases (the closest-to-chaining orbits) */
    int totch=0,totover=0; for(int t=0;t<nth;t++){totch+=A[t].nch;totover+=A[t].chover;}
    printf("\n  near-chaining orbits (two excursions with 2nd-smallest amin <= %.0f): %d (+%d over)\n",CHTHRESH,totch,totover);
    printf("    n           v1(floor)  h1(height)  amin1     v2       h2     amin2\n");
    /* print up to 15 with smallest amin2=v2-h2 */
    chain_t*allc=malloc(sizeof(chain_t)*(size_t)(totch+1)); int nac=0;
    for(int t=0;t<nth;t++)for(int i=0;i<A[t].nch;i++)allc[nac++]=A[t].CH[i];
    for(int p=0;p<15 && p<nac;p++){ int bi=p; double bb=allc[p].v2-allc[p].h2;
        for(int i=p+1;i<nac;i++){double a2=allc[i].v2-allc[i].h2; if(a2<bb){bb=a2;bi=i;}}
        chain_t tmp=allc[p];allc[p]=allc[bi];allc[bi]=tmp; chain_t*c=&allc[p];
        printf("   %10llu   %7.2f   %7.2f   %6.2f   %7.2f  %6.2f  %6.2f\n",
            (unsigned long long)c->n,c->v1,c->h1,c->v1-c->h1,c->v2,c->h2,c->v2-c->h2);
    }
    printf("\n  (amin = floor - height; excursion is A-critical for A>=amin. amin1 is the\n");
    printf("   orbit's deepest excursion, amin2 the second.  amin2>0 with margin => the\n");
    printf("   second excursion is FAR from critical: exits avoid the critical locus.)\n");
    free(allc); for(int t=0;t<nth;t++)free(A[t].CH); free(A);
    return 0;
}
