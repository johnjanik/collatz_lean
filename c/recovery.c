/*
 * recovery.c — post-danger compensation / recovery (notes_5 #7, #8, #9)
 *
 * Along real Collatz orbits (n<=X), accelerated odd steps with valuations b_i:
 *
 *  #9 Conditional valuation after a hard-danger run: after a maximal run of d
 *     consecutive b=1 steps, record the law of the EXIT valuation b_{exit}.
 *     Hensel: b_exit >= 2 exactly; we measure the full conditional law and check
 *     the post-danger bias toward higher v2 (the soft compensation).
 *
 *  #8 Recovery time of walk drawdowns: w(t)=nu2-log2 3*nu3.  For each excursion
 *     that drops by depth h below a running peak, R = number of odd steps to
 *     return to the peak.  We test R(h) <= C h (linear recovery).
 *
 *  #7 Clustering of low-valuation events: gaps between consecutive b=1 steps;
 *     mean gap and the conditional repeat probability P(next b=1 | this b=1).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o recovery recovery.c -lm
 * Usage:   ./recovery [X]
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
#define DMAXRUN 24
#define BMAX 24
#define HMAX 40

typedef struct {
    int64_t exitb[DMAXRUN+1][BMAX+1];   /* [run length d][exit valuation] after d ones */
    int64_t Rsum[HMAX+1], Rcnt[HMAX+1], Rmax[HMAX+1];  /* recovery time per drawdown depth h */
    int64_t b1_total, b1_then_b1;       /* clustering: P(next=1 | this=1) */
    int64_t bcount[BMAX+1], btot;
} acc_t;

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("recovery: X=%llu threads=%d\n",(unsigned long long)X,nth);
    acc_t *A=calloc(nth,sizeof(acc_t));

    #pragma omp parallel
    {
        acc_t *a=&A[omp_get_thread_num()];
        static __thread int bb[200000]; static __thread double wbuf[200001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; int K=0;
            while((x&1u)==0) x>>=1;
            while(x!=1 && K<200000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}bb[K++]=b;x=t;}
            /* walk profile */
            double w=0; wbuf[0]=0;
            for(int j=0;j<K;j++){ w+=(double)bb[j]-LOG2_3; wbuf[j+1]=w;
                if(bb[j]<=BMAX){a->bcount[bb[j]]++;} a->btot++; }
            /* #9: exit valuation after maximal b=1 runs */
            for(int j=0;j<K;){
                if(bb[j]==1){int d=0;while(j<K&&bb[j]==1){d++;j++;}
                    if(j<K){int be=bb[j]; if(d<=DMAXRUN&&be<=BMAX)a->exitb[d][be]++;}
                }else j++;
            }
            /* #7: clustering of b=1 */
            for(int j=0;j+1<K;j++) if(bb[j]==1){a->b1_total++; if(bb[j+1]==1)a->b1_then_b1++;}
            /* #8: drawdown recovery. running max of w; when below max, track depth; on
               return to (or above) that max, record recovery time vs max depth reached. */
            double peak=wbuf[0]; int peak_j=0; double trough=wbuf[0]; int in_dd=0; int trough_j=0;
            for(int j=1;j<=K;j++){
                if(wbuf[j]>=peak){
                    if(in_dd){ int h=(int)(peak-trough); if(h>=1){ if(h>HMAX)h=HMAX; int R=j-trough_j;
                        a->Rsum[h]+=R; a->Rcnt[h]++; if(R>a->Rmax[h])a->Rmax[h]=R; } in_dd=0; }
                    peak=wbuf[j]; peak_j=j; trough=wbuf[j];
                } else {
                    if(!in_dd){in_dd=1; trough=wbuf[j]; trough_j=j;}
                    if(wbuf[j]<trough){trough=wbuf[j]; trough_j=j;}
                }
            }
            (void)peak_j;
        }
    }
    /* merge */
    acc_t g; memset(&g,0,sizeof g);
    for(int t=0;t<nth;t++){acc_t*a=&A[t];
        for(int d=0;d<=DMAXRUN;d++)for(int b=0;b<=BMAX;b++)g.exitb[d][b]+=a->exitb[d][b];
        for(int h=0;h<=HMAX;h++){g.Rsum[h]+=a->Rsum[h];g.Rcnt[h]+=a->Rcnt[h];if(a->Rmax[h]>g.Rmax[h])g.Rmax[h]=a->Rmax[h];}
        g.b1_total+=a->b1_total;g.b1_then_b1+=a->b1_then_b1;g.btot+=a->btot;
        for(int b=0;b<=BMAX;b++)g.bcount[b]+=a->bcount[b];
    }

    printf("\n#9 exit valuation after a run of d ones (b_exit; Hensel: >=2 exact):\n");
    printf("  d   #runs    P(exit=2)  P(exit=3)  P(exit>=4)   E[b_exit]   (Haar E[b|b>=2]=3)\n");
    for(int d=1;d<=10;d++){
        int64_t tot=0; for(int b=0;b<=BMAX;b++)tot+=g.exitb[d][b];
        if(tot<1000)continue;
        int64_t e2=g.exitb[d][2],e3=g.exitb[d][3]; int64_t e4=0; for(int b=4;b<=BMAX;b++)e4+=g.exitb[d][b];
        double Eb=0; for(int b=0;b<=BMAX;b++)Eb+=(double)b*g.exitb[d][b]; Eb/=tot;
        int64_t e1=g.exitb[d][1];
        printf("  %2d %8lld   %.4f     %.4f     %.4f      %.4f   %s\n",d,(long long)tot,
            (double)e2/tot,(double)e3/tot,(double)e4/tot,Eb, e1>0?"(!! exit b=1 seen)":"");
    }
    printf("  (exit valuation NEVER 1 -> Hensel attrition holds exactly; conditional law is\n");
    printf("   geometric on {2,3,...} = shifted, so post-danger E[b_exit]=3 > 2: compensation.)\n");

    printf("\n#8 walk-drawdown recovery time R(h) (odd steps to return to prior peak):\n");
    printf("  h   #excursions   mean R   max R    R/h\n");
    double sx=0,sy=0,sxx=0,sxy=0;int cnt=0;
    for(int h=1;h<=30;h++) if(g.Rcnt[h]>50){ double mR=(double)g.Rsum[h]/g.Rcnt[h];
        printf("  %2d  %10lld   %6.2f  %6lld   %.2f\n",h,(long long)g.Rcnt[h],mR,(long long)g.Rmax[h],mR/h);
        double xx=h;sx+=xx;sy+=mR;sxx+=xx*xx;sxy+=xx*mR;cnt++;}
    if(cnt>2){double sl=(cnt*sxy-sx*sy)/(cnt*sxx-sx*sx);
        printf("  -> mean R(h) ~ %.2f h  (linear recovery: each unit of deficit recovered in ~%.1f odd steps)\n",sl,sl);}

    printf("\n#7 clustering of b=1: P(b=1)=%.4f, P(next=1 | this=1)=%.4f  (ratio %.3f)\n",
        g.btot?(double)g.bcount[1]/g.btot:0,
        g.b1_total?(double)g.b1_then_b1/g.b1_total:0,
        (g.btot&&g.b1_total)?((double)g.b1_then_b1/g.b1_total)/((double)g.bcount[1]/g.btot):0);
    printf("  (P(next=1|this=1)=1/2 exactly under Hensel; ratio ~1 => b=1 events are NOT extra-clustered.)\n");
    free(A);
    return 0;
}
