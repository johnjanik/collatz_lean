/*
 * mod4_arch.c — mod-4 run architecture along growing sub-equilibrium ascents (pvt_7)
 *
 * The residual Case-II obstruction is flat: P(x = 3 mod 4) ~ 0.66 along the ascent
 * (same bias at mod 4,16,64), and x = 3 mod 4 <=> v2(3x+1)=1.  pvt_7: can a growing
 * orbit sustain P(3 mod 4) high enough to keep mean v2 < log2 3?  Since 3-mod-4 runs
 * ARE hard runs (already proved subcritical), the bias cannot come from long runs.
 * We measure, over the growing ascents (rise to peak) of sub-equilibrium tails:
 *   - hard-run (3 mod 4 run) length distribution, mean, max;
 *   - mod-4 transition probabilities 3->3, 3->1, 1->3, 1->1  (vs Haar 1/2);
 *   - whether interruptions (1 mod 4 / b>=2 steps) cause height loss or pause;
 *   - the 3-mod-4 frequency and implied mean v2.
 * The question: is P(3->3) biased above 1/2 (a sustaining mechanism), or 1/2
 * (the bias is run-structure that must regress = mod-4 equidistribution)?
 *
 * Compile: gcc -O3 -march=native -fopenmp -o mod4_arch mod4_arch.c -lm
 * Usage:   ./mod4_arch [X]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
static const double L3=1.5849625007211561815;
#define UF 12.0
#define CC 2.0
#define RUNMAX 40

typedef struct {
    int64_t trans[2][2];          /* [from 3?][to 3?] : 0=1mod4, 1=3mod4 */
    int64_t runhist[RUNMAX+1]; int64_t nrun; int maxrun;
    int64_t n3, ntot;             /* freq of 3 mod 4 */
    double dh_b1, dh_be;          /* mean height change on b=1 vs b>=2 step */
    int64_t cb1, cbe;
} acc_t;

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("mod4_arch: X=%llu threads=%d (sub-eq ascents to peak)\n",(unsigned long long)X,nth);
    acc_t *A=calloc(nth,sizeof(acc_t));

    #pragma omp parallel
    {
        acc_t *a=&A[omp_get_thread_num()];
        static __thread int b[300000]; static __thread float u[300001]; static __thread int r4[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; u[0]=(float)log2((double)s); r4[0]=(int)((uint64_t)x&3u);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=(float)(log2((double)s)-w);x=t;r4[K+1]=(int)((uint64_t)x&3u);K++;}
            /* longest sub-equilibrium high-regime tail */
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<60)continue;
            int pk=bi; for(int t=bi;t<=bj;t++)if(u[t]>u[pk])pk=t;   /* peak */
            /* analyze the ascent [bi, pk] */
            int curr=0;
            for(int t=bi;t<pk;t++){
                int is3 = (r4[t]==3)?1:0;       /* x_t = 3 mod 4 <=> b_t=1 */
                a->ntot++; if(is3)a->n3++;
                int next3 = (r4[t+1]==3)?1:0;
                a->trans[is3][next3]++;
                /* hard-run length: consecutive is3 */
                if(is3){curr++;} else { if(curr>0){int c=curr>RUNMAX?RUNMAX:curr;a->runhist[c]++;a->nrun++;if(curr>a->maxrun)a->maxrun=curr;} curr=0; }
                /* height change on this step */
                double dh=u[t+1]-u[t];
                if(b[t]==1){a->dh_b1+=dh;a->cb1++;} else {a->dh_be+=dh;a->cbe++;}
            }
            if(curr>0){int c=curr>RUNMAX?RUNMAX:curr;a->runhist[c]++;a->nrun++;if(curr>a->maxrun)a->maxrun=curr;}
        }
    }
    acc_t g; memset(&g,0,sizeof g);
    for(int t=0;t<nth;t++){acc_t*p=&A[t];
        for(int i=0;i<2;i++)for(int j=0;j<2;j++)g.trans[i][j]+=p->trans[i][j];
        for(int i=0;i<=RUNMAX;i++)g.runhist[i]+=p->runhist[i]; g.nrun+=p->nrun; if(p->maxrun>g.maxrun)g.maxrun=p->maxrun;
        g.n3+=p->n3;g.ntot+=p->ntot;g.dh_b1+=p->dh_b1;g.cb1+=p->cb1;g.dh_be+=p->dh_be;g.cbe+=p->cbe; }

    double p3=(double)g.n3/g.ntot;
    printf("\nP(x = 3 mod 4) along ascents = %.4f  (Haar 0.5);  implied mean v2 = %.4f (log2 3=%.4f)\n",
        p3, p3*1.0 + (1-p3)*( /* E[b|b>=2] approx */ 3.0 ), L3);
    printf("\nmod-4 transition probabilities (along sub-equilibrium ascents):\n");
    int64_t f1=g.trans[1][0]+g.trans[1][1], f0=g.trans[0][0]+g.trans[0][1];
    printf("  3->3 = %.4f   3->1 = %.4f   (Haar 0.5/0.5; >0.5 sustains the bias)\n",
        (double)g.trans[1][1]/f1,(double)g.trans[1][0]/f1);
    printf("  1->3 = %.4f   1->1 = %.4f\n",(double)g.trans[0][1]/f0,(double)g.trans[0][0]/f0);
    printf("  stationary P(3) of this 2-state chain = %.4f  (1->3)/((1->3)+(3->1))\n",
        (double)g.trans[0][1]/f0 / ((double)g.trans[0][1]/f0 + (double)g.trans[1][0]/f1));

    printf("\nhard-run (3 mod 4 run) length: mean=%.3f max=%d\n",
        g.nrun? ({double s=0;for(int i=1;i<=RUNMAX;i++)s+=(double)i*g.runhist[i];s/g.nrun;}):0, g.maxrun);
    printf("  run-length tail: ");
    for(int i=1;i<=8;i++)printf("L%d:%.3f ",i,(double)g.runhist[i]/g.nrun); printf("\n");

    printf("\nheight change per step: b=1 (3 mod4) dh=%.4f ; b>=2 (1 mod4) dh=%.4f\n",
        g.cb1?g.dh_b1/g.cb1:0, g.cbe?g.dh_be/g.cbe:0);
    printf("  => b=1 steps RISE, b>=2 steps FALL; the ascent is a staircase of short hard runs.\n");
    printf("  Question: is 3->3 > 1/2 (a sustaining bias) or ~1/2 (regresses = mod-4 equidistribution)?\n");
    free(A);
    return 0;
}
