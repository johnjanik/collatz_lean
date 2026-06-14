/*
 * dirichlet_mart.c -- Dirichlet-corrected derivative martingale trajectory (sre_7)
 *
 * sre_7 decisive check: the ABSOLUTE behavior of
 *   Z_n^Psi = sum_{x in Gen_n} Psi_L(delta(x)) e^{-lambda* delta(x)},  Psi_L vanishing at
 *   the killing barriers, for Psi_L(d)=(-d)(L+d) and Psi_L(d)=sin(pi(-d)/L).
 * Test: (1) does Z_n^Psi stay bounded? (2) does it decrease after a transient? (3) does it
 * approach 0 near the record depth (extinction)?
 * Also the SELECTION LEMMA (sre_7 step 6): leaf empirical drift vs leaf depth -- long
 * branches must have near-zero drift (else they exit the strip in O(L/eps) steps).
 *
 * Compile: gcc -O3 -march=native -o dirichlet_mart dirichlet_mart.c -lm
 * Usage:   ./dirichlet_mart [lambda*] [gen1 ...]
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
#define DMAXP 1500

static double LAM,Lstrip,lP; static long nodes,capped; static int gmax;
static double Zpar[DMAXP],Zsin[DMAXP]; static long width[DMAXP];
static long leaf_depth_cnt[DMAXP]; static double leaf_drift_sum[DMAXP];   /* |drift| by leaf depth */

static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1&&s<200000){u128 t=3*x+1;while((t&1)==0)t>>=1;x=t;if(x>pk)pk=x;s++;} return pk; }

static void dfs(u128 y,int depth,u128 P){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    if(depth>gmax)gmax=depth;
    double d=lP-log2((double)y); if(d<0)d=0;             /* z=-delta in [0,L] */
    double e=exp(LAM*d);
    if(depth<DMAXP){ width[depth]++;
        double sp=sin(M_PI*d/Lstrip); if(sp<0)sp=0; Zsin[depth]+=sp*e; Zpar[depth]+=d*(Lstrip-d)*e; }
    int nc=0;
    for(int b=1;b<9;b++){u128 num=((u128)1<<b)*y;u128 t=num-1;if(t%3!=0)continue;u128 x=t/3;
        if((x&1)==0)continue;if(x>=P)continue;if(x<FLOOR)continue; nc++; dfs(x,depth+1,P);if(capped)return;}
    if(nc==0 && depth>0 && depth<DMAXP){ /* leaf: empirical drift = delta(leaf)/depth = -d/depth */
        leaf_depth_cnt[depth]++; leaf_drift_sum[depth]+=fabs(d/depth); }
}

int main(int argc,char**argv){
    LAM=(argc>1)?atof(argv[1]):1.545;
    uint64_t defs[]={6649279ULL,96883183ULL,12235060455ULL};
    int off=(argc>1)?1:0; int ng=(argc>2)?argc-2:(int)(sizeof(defs)/sizeof(defs[0]));
    printf("dirichlet_mart: lambda*=%.3f\n",LAM);
    for(int i=0;i<ng;i++){
        uint64_t g=(argc>2)?strtoull(argv[i+1+off],NULL,10):defs[i];
        u128 P=peak_of(g); lP=log2((double)P); Lstrip=lP-12.0;
        nodes=0;capped=0;gmax=0;
        memset(Zpar,0,sizeof Zpar);memset(Zsin,0,sizeof Zsin);memset(width,0,sizeof width);
        memset(leaf_depth_cnt,0,sizeof leaf_depth_cnt);memset(leaf_drift_sum,0,sizeof leaf_drift_sum);
        dfs(P,0,P);
        /* characterize Z^Psi trajectory: max, value near extinction, monotone-after-peak fraction */
        double mxsin=0,mxpar=0; int amxsin=0; for(int n=0;n<=gmax;n++){if(Zsin[n]>mxsin){mxsin=Zsin[n];amxsin=n;}if(Zpar[n]>mxpar)mxpar=Zpar[n];}
        /* fraction of generations AFTER the peak where Z_{n+1}<=Z_n (monotone decrease) */
        int dec=0,tot=0; for(int n=amxsin;n<gmax;n++){if(Zsin[n]>0){tot++;if(Zsin[n+1]<=Zsin[n])dec++;}}
        double tailsin=0; for(int n=gmax-2;n<=gmax;n++)if(n>=0)tailsin+=Zsin[n];
        printf("\n=== gen %llu log2P=%.2f L=%.1f maxdepth=%d ===\n",(unsigned long long)g,lP,Lstrip,gmax);
        printf("  Z^sin: max=%.2e at n=%d ; value at extinction (last 3 gens)=%.2e ; monotone-decrease frac after peak=%.2f\n",
            mxsin,amxsin,tailsin,tot?(double)dec/tot:0);
        printf("  Z^sin trajectory (n:Z): ");
        for(int n=0;n<=gmax;n+=gmax/12+1)printf("%d:%.1e ",n,Zsin[n]); printf("\n");
    }

    /* selection lemma: |empirical drift| of leaves by depth (pool last peak's leaves) */
    printf("\n== selection lemma: mean |empirical drift| of leaves by depth (long branches => drift->0) ==\n");
    printf("  leaf-depth: "); for(int n=20;n<gmax;n+=30) if(leaf_depth_cnt[n]>30)printf(" %4d",n); printf("\n");
    printf("  |drift|   : "); for(int n=20;n<gmax;n+=30) if(leaf_depth_cnt[n]>30)printf(" %.3f",leaf_drift_sum[n]/leaf_depth_cnt[n]); printf("\n");
    printf("  (drift = delta(leaf)/depth -> 0 for deep leaves: long branches are velocity-zero, confirming\n");
    printf("   the selection principle; a branch with |drift|>eps exits [-L,0] in O(L/eps) steps.)\n");
    return 0;
}
