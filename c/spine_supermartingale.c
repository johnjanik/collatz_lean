/*
 * spine_supermartingale.c -- spine law & direct (super)martingale check (sre_3)
 *
 * The peak tree carries the martingale h(delta)=e^{-lambda* delta}, lambda*=1.545.  Two
 * tests:
 *  (A) DIRECT (super)martingale.  Per node x, the many-to-one ratio
 *        R(x) = sum_{children y} h(delta_y)/h(delta_x) = sum_{valid b} e^{-lambda* s_b},
 *      s_b=b-log2 3.  E[R]=phi(lambda*)=1 (martingale in mean).  We measure R(x) binned by
 *      delta: where is R<=1 (supermartingale / killing) vs R>1?  The "bounded set" where
 *      R>1 is the bulk; near the barriers (peak delta=0, floor) the walk should be killed.
 *  (B) SPINE.  The deepest path P~>leaf is the size-biased spine of the critical BRW.  Its
 *      valuation law and deficit drift (mean s_b along the spine) say which branches go
 *      deep: a drift toward the floor (negative) with b=1-heavy law confirms the spine
 *      descends to absorption.  Compare to the global offspring law (mean b=2.39, drift
 *      +0.805): the spine should be size-biased the OTHER way.
 *
 * Compile: gcc -O3 -march=native -o spine_supermartingale spine_supermartingale.c -lm
 * Usage:   ./spine_supermartingale [lambda*] [gen1 ...]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static const double L3=1.5849625007211561815;
#define FLOOR 4096ULL
#define NODECAP 25000000L
#define DB 70
#define BMAX 9
#define DMAXP 1500

static double LAM; static long nodes,capped; static double lP;
static double Rsum[DB]; static long Rn[DB]; static long Rle1[DB];   /* per delta-bin: sum R, count, #R<=1 */
static long edgeB_byd[DB][BMAX];                                    /* edge valuation by delta-bin */
static int curpath[DMAXP]; static int spine[DMAXP]; static int spinelen; static int gmaxdepth;

static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1&&s<200000){u128 t=3*x+1;while((t&1)==0)t>>=1;x=t;if(x>pk)pk=x;s++;} return pk; }

static void dfs(u128 y,int depth,u128 P){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    if(depth>gmaxdepth){ gmaxdepth=depth; spinelen=depth; for(int i=0;i<depth;i++)spine[i]=curpath[i]; }
    double dy=log2((double)y)-lP; int db=(int)(-dy); if(db<0)db=0; if(db>=DB)db=DB-1;
    u128 preds[BMAX]; int pb[BMAX]; int np=0;
    for(int b=1;b<BMAX;b++){ u128 num=((u128)1<<b)*y; u128 t=num-1; if(t%3!=0)continue; u128 x=t/3;
        if((x&1)==0)continue; if(x>=P)continue; if(x<FLOOR)continue; preds[np]=x; pb[np]=b; np++; }
    double R=0; for(int i=0;i<np;i++) R+=exp(-LAM*(pb[i]-L3));
    Rsum[db]+=R; Rn[db]++; if(R<=1.0+1e-12)Rle1[db]++;
    for(int i=0;i<np;i++){ if(pb[i]<BMAX)edgeB_byd[db][pb[i]]++; }
    for(int i=0;i<np;i++){ if(depth<DMAXP)curpath[depth]=pb[i]; dfs(preds[i],depth+1,P); if(capped)return; }
}

int main(int argc,char**argv){
    LAM=(argc>1)?atof(argv[1]):1.545;
    uint64_t defs[]={6649279ULL,96883183ULL,217740015ULL,1200991791ULL,12235060455ULL};
    int off=(argc>1)?1:0; int ng=(argc>2)?argc-2:(int)(sizeof(defs)/sizeof(defs[0]));
    printf("spine_supermartingale: lambda*=%.3f\n",LAM);
    double aggRsum[DB]; long aggRn[DB],aggRle[DB]; long aggEdge[DB][BMAX]; long spineB[BMAX];
    memset(aggRsum,0,sizeof aggRsum);memset(aggRn,0,sizeof aggRn);memset(aggRle,0,sizeof aggRle);
    memset(aggEdge,0,sizeof aggEdge);memset(spineB,0,sizeof spineB);
    double spineDriftSum=0; long spineSteps=0;

    for(int i=0;i<ng;i++){
        uint64_t g=(argc>2)?strtoull(argv[i+1+off],NULL,10):defs[i];
        u128 P=peak_of(g); lP=log2((double)P);
        nodes=0;capped=0;gmaxdepth=0;spinelen=0;
        memset(Rsum,0,sizeof Rsum);memset(Rn,0,sizeof Rn);memset(Rle1,0,sizeof Rle1);memset(edgeB_byd,0,sizeof edgeB_byd);
        dfs(P,0,P);
        for(int d=0;d<DB;d++){aggRsum[d]+=Rsum[d];aggRn[d]+=Rn[d];aggRle[d]+=Rle1[d];for(int b=0;b<BMAX;b++)aggEdge[d][b]+=edgeB_byd[d][b];}
        for(int k=0;k<spinelen;k++){ int b=spine[k]; if(b<BMAX)spineB[b]++; spineDriftSum+=(b-L3); spineSteps++; }
        printf("  gen %-12llu log2P=%.2f nodes=%ld%s spineLen=%d\n",(unsigned long long)g,lP,nodes,capped?"*":"",spinelen);
    }

    printf("\n== (A) direct martingale: R(delta)=sum_children e^{-lambda*(b-log2 3)} vs 1 ==\n");
    printf("  delta : "); for(int d=0;d<DB;d+=4) if(aggRn[d]>2000)printf(" %4d",-d); printf("\n");
    printf("  E[R]  : "); for(int d=0;d<DB;d+=4) if(aggRn[d]>2000)printf(" %.2f",aggRsum[d]/aggRn[d]); printf("\n");
    printf("  fracR<=1:"); for(int d=0;d<DB;d+=4) if(aggRn[d]>2000)printf(" %.2f",(double)aggRle[d]/aggRn[d]); printf("\n");
    double tR=0; long tn=0; for(int d=0;d<DB;d++){tR+=aggRsum[d];tn+=aggRn[d];}
    printf("  global E[R] = %.4f (=phi(lambda*), should be ~1 = martingale in mean)\n",tn?tR/tn:0);

    printf("\n== (B) spine (deepest path) valuation law vs global offspring law ==\n");
    long st=0; for(int b=0;b<BMAX;b++)st+=spineB[b];
    printf("  spine b-law : "); for(int b=1;b<7;b++) printf("p_%d=%.3f ",b,st?(double)spineB[b]/st:0); printf("\n");
    printf("  spine mean b = %.3f ; spine deficit drift mean(b-log2 3) = %+.4f (negative => descends to floor)\n",
        st? ({double m=0;for(int b=1;b<BMAX;b++)m+=(double)spineB[b]/st*b; m;}):0, spineSteps?spineDriftSum/spineSteps:0);
    printf("  (global offspring: mean b=2.39, drift +0.805.  spine size-biased toward b=1 => the deep\n");
    printf("   branches are the descending ones; the spine is killed at the floor.)\n");

    printf("\n== edge valuation law by depth-into-tree (delta): shallow vs deep ==\n");
    printf("  delta : "); for(int d=0;d<DB;d+=8) if(aggRn[d]>2000)printf("   %4d",-d); printf("\n");
    printf("  meanb : "); for(int d=0;d<DB;d+=8){ if(aggRn[d]<=2000)continue; long tot=0;double mb=0; for(int b=1;b<BMAX;b++){tot+=aggEdge[d][b];mb+=(double)b*aggEdge[d][b];} printf("   %.2f",tot?mb/tot:0);} printf("\n");
    return 0;
}
