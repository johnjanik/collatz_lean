/*
 * deficit_rank.c -- deficit-based branching martingale for the peak tree (sre_3)
 *
 * The peak-rooted confined ascent tree is CRITICAL (mean offspring 1.00) and no value-power
 * rank subcriticalizes it.  sre_3: try a DEFICIT-based rank.  An inverse edge with valuation
 * b changes the deficit delta = log2(x/P) = sum(b_i - log2 3) by s_b = b - log2 3.  A
 * positive harmonic function h(delta)=e^{-lambda*delta} is a martingale on the branching iff
 *     phi(lambda) := E[ sum_{offspring b} e^{-lambda s_b} ] = 1.
 * phi(0)=E[#offspring]=1 (the trivial critical solution).  A NONTRIVIAL root lambda*!=0 gives
 * a real martingale/rank; it exists iff phi'(0) = E[sum_offspring s_b] != 0 (phi convex,
 * min off 0).  We measure:
 *   - the offspring-edge valuation law p_b = (#edges with val b)/(#nodes), sum p_b = mean
 *     offspring ~ 1;
 *   - phi(lambda) = sum_b p_b e^{-lambda(b-log2 3)} and its nontrivial root lambda*;
 *   - phi'(0) = -sum_b p_b (b - log2 3)  (offspring deficit drift);
 *   - E[#offspring | delta bin] (is criticality delta-uniform or delta-dependent?).
 *
 * Compile: gcc -O3 -march=native -o deficit_rank deficit_rank.c -lm
 * Usage:   ./deficit_rank [gen1 ...]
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
#define NODECAP 30000000L
#define BMAX 8
#define DB 70                 /* delta bins, delta in (-DB,0] */

static long nodes,capped; static double lP;
static long Nb[BMAX];                       /* offspring edges by valuation b */
static long dbNode[DB]; static long dbOff[DB];   /* per delta-bin: nodes, offspring */

static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1 && s<200000){ u128 t=3*x+1; while((t&1)==0)t>>=1; x=t; if(x>pk)pk=x; s++; } return pk; }

static void dfs(u128 y,u128 P){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    double dy=log2((double)y)-lP; int db=(int)(-dy); if(db<0)db=0; if(db>=DB)db=DB-1;
    dbNode[db]++;
    int off=0; u128 preds[BMAX]; int pb[BMAX]; int np=0;
    for(int b=1;b<BMAX;b++){
        u128 num=((u128)1<<b)*y; u128 t=num-1; if(t%3!=0)continue; u128 x=t/3;
        if((x&1)==0)continue; if(x>=P)continue; if(x<FLOOR)continue;
        preds[np]=x; pb[np]=b; np++;
    }
    off=np; dbOff[db]+=off;
    for(int i=0;i<np;i++){ Nb[pb[i]]++; dfs(preds[i],P); if(capped)return; }
}

int main(int argc,char**argv){
    uint64_t defs[]={6649279ULL,96883183ULL,217740015ULL,1200991791ULL,12235060455ULL};
    int ng=(argc>1)?argc-1:(int)(sizeof(defs)/sizeof(defs[0]));
    printf("deficit_rank: harmonic exponent of the peak-rooted critical branching tree\n\n");
    /* aggregate offspring law across all peaks */
    long aggNb[BMAX]; memset(aggNb,0,sizeof aggNb); long aggNodes=0;
    long aggdbN[DB]; long aggdbO[DB]; memset(aggdbN,0,sizeof aggdbN); memset(aggdbO,0,sizeof aggdbO);
    for(int i=0;i<ng;i++){
        uint64_t g=(argc>1)?strtoull(argv[i+1],NULL,10):defs[i];
        u128 P=peak_of(g); lP=log2((double)P);
        nodes=0;capped=0;memset(Nb,0,sizeof Nb);memset(dbNode,0,sizeof dbNode);memset(dbOff,0,sizeof dbOff);
        dfs(P,P);
        double po=0; for(int b=1;b<BMAX;b++)po+=(double)Nb[b]; po/=nodes;
        double drift=0; for(int b=1;b<BMAX;b++)drift+=(double)Nb[b]/nodes*(b-L3);
        printf("  gen %-12llu log2P=%.2f nodes=%ld%s meanOff=%.4f  offDrift sum p_b(b-log23)=%+.4f\n",
            (unsigned long long)g,lP,nodes,capped?"*":"",po,drift);
        for(int b=1;b<BMAX;b++){aggNb[b]+=Nb[b];}
        aggNodes+=nodes;
        for(int d=0;d<DB;d++){aggdbN[d]+=dbNode[d];aggdbO[d]+=dbOff[d];}
    }

    /* aggregate offspring law p_b */
    printf("\n== aggregate offspring-edge valuation law p_b = (#edges val b)/(#nodes) ==\n  ");
    double pb[BMAX]; double meanoff=0,drift=0;
    for(int b=1;b<BMAX;b++){ pb[b]=(double)aggNb[b]/aggNodes; meanoff+=pb[b]; drift+=pb[b]*(b-L3);
        printf("p_%d=%.4f ",b,pb[b]); }
    printf("\n  sum p_b (mean offspring) = %.4f ;  phi'(0) drift = sum p_b(b-log23) = %+.5f\n",meanoff,drift);

    /* phi(lambda) = sum_b p_b e^{-lambda (b - log2 3)} ; find nontrivial root */
    printf("\n== phi(lambda) = E[sum_offspring e^{-lambda(b-log2 3)}]  (phi(0)=meanOff; root!=0 => rank) ==\n");
    printf("  lambda :"); for(double L=-2.0;L<=3.01;L+=0.5)printf(" %5.1f",L); printf("\n");
    printf("  phi    :");
    double prev=0,prevL=0; double root=0; int haveroot=0;
    for(double L=-2.0;L<=3.01;L+=0.25){ double ph=0; for(int b=1;b<BMAX;b++)ph+=pb[b]*exp(-L*(b-L3));
        if(fmod(L,0.5)<1e-9||fmod(L,0.5)>0.5-1e-9)printf(" %5.2f",ph);
        if(L>-2.0 && !haveroot && fabs(L)>1e-6){ if((prev-1.0)*(ph-1.0)<0 && fabs(prevL)>1e-6){ root=prevL+(prevL-L)*(1.0-prev)/(prev-ph)*-1; haveroot=1; } }
        prev=ph;prevL=L;
    }
    printf("\n");
    /* refined root search away from 0 */
    haveroot=0; double pa=0;
    for(double L=0.02;L<=4.0;L+=0.01){ double ph=0; for(int b=1;b<BMAX;b++)ph+=pb[b]*exp(-L*(b-L3));
        if(L>0.02 && (pa-1.0)*(ph-1.0)<=0){ root=L-0.005; haveroot=1; break;} pa=ph; }
    if(!haveroot){ pa=0; for(double L=-0.02;L>=-4.0;L-=0.01){ double ph=0; for(int b=1;b<BMAX;b++)ph+=pb[b]*exp(-L*(b-L3));
        if(L<-0.02 && (pa-1.0)*(ph-1.0)<=0){ root=L+0.005; haveroot=1; break;} pa=ph; } }
    if(haveroot) printf("  NONTRIVIAL harmonic exponent lambda* = %.3f => martingale h(delta)=exp(-%.3f*delta) EXISTS\n",root,root);
    else printf("  NO nontrivial root (phi min at lambda=0): the critical tree is balanced, no exponential deficit rank\n");

    /* E[#offspring | delta bin] */
    printf("\n== E[#offspring | delta] (delta = log2(x/P); is criticality delta-uniform?) ==\n");
    printf("  delta : "); for(int d=0;d<DB;d+=4) if(aggdbN[d]>1000)printf(" %3d",-d); printf("\n");
    printf("  E[off]: "); for(int d=0;d<DB;d+=4) if(aggdbN[d]>1000)printf(" %.2f",(double)aggdbO[d]/aggdbN[d]); printf("\n");
    printf("  (>1 supercritical, <1 subcritical; if it crosses 1 with delta, a deficit drift exists.)\n");
    return 0;
}
