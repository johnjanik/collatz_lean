/*
 * bulk_killing.c -- test R3's Bulk killing lemma (dd_critique2)
 *
 * R3 ((P)=>depth<=KL) is the dangerous arrow. It needs the BULK KILLING LEMMA: there is
 * beta_Q>0 such that every QSD-bulk node terminates (is a confined leaf: no admissible
 * confined predecessor) with probability >= beta_Q, giving a per-step extinction rate, hence
 * survival ~ (1-beta_Q)^n and the extinction estimate Pr(depth>=n) <= C e^{-gamma n/L}.
 *
 * We measure, per peak P (a range of L), restricted to the QSD bulk z in [zlo,zhi]:
 *   (1) beta_leaf = fraction of bulk nodes that are confined LEAVES (no confined predecessor);
 *   (2) the branch-depth tail: max depth, and the exponential decay rate of Pr(depth>=n);
 *   (3) max depth / L (the extinction-estimate constant), L-stability.
 *
 * Compile: gcc -O3 -march=native -o bulk_killing bulk_killing.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define FLOOR 4096ULL
#define NODECAP 12000000L
#define ZLO 1.0
#define ZHI 15.0
#define MAXD 600

static double lP; static long nodes,capped;
static long bulk_nodes, bulk_leaves;
static long depth_count[MAXD];   /* nodes at each depth (from root) */
static int maxdepth;

static inline int inbulk(double z){ return z>=ZLO && z<=ZHI; }
static u128 peak_of(uint64_t g){u128 x=g,pk=g;int s=0;while(x!=1&&s<200000){u128 t=3*x+1;while((t&1)==0)t>>=1;x=t;if(x>pk)pk=x;s++;}return pk;}
static int has_pred(u128 y,u128 P){ /* does y have an admissible confined predecessor? */
    for(int b=1;b<9;b++){u128 t=((u128)1<<b)*y;if((unsigned)(t%3)!=1u)continue;u128 x=(t-1)/3;
        if((x&1)==0)continue;if(x>=P)continue;if(x<FLOOR)continue;return 1;}
    return 0;
}
static void dfs(u128 y,u128 P,int d){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    double z=lP-log2((double)y);
    if(inbulk(z)){ bulk_nodes++; if(!has_pred(y,P))bulk_leaves++;
        if(d<MAXD)depth_count[d]++; if(d>maxdepth)maxdepth=d; }
    for(int b=1;b<9;b++){u128 t=((u128)1<<b)*y;if((unsigned)(t%3)!=1u)continue;u128 x=(t-1)/3;
        if((x&1)==0)continue;if(x>=P)continue;if(x<FLOOR)continue;dfs(x,P,d+1);if(capped)return;}
}
int main(int argc,char**argv){
    uint64_t defs[]={4255ULL,63728127ULL,6649279ULL,1200991791ULL,96883183ULL};
    int ng=(argc>1)?argc-1:5;
    printf("bulk_killing: R3 Bulk killing lemma test (dd_critique2). bulk z in [%.0f,%.0f]\n",ZLO,ZHI);
    printf("  gen          log2P  L     beta_leaf(bulk)  maxDepth  maxDepth/L  tailRate(per-gen)\n");
    for(int i=0;i<ng;i++){ uint64_t g=(argc>1)?strtoull(argv[i+1],NULL,10):defs[i];
        u128 P=peak_of(g); lP=log2((double)P); double L=lP-12.0;
        bulk_nodes=bulk_leaves=0; memset(depth_count,0,sizeof(depth_count)); maxdepth=0; nodes=0;capped=0;
        dfs(P,P,0);
        double beta=bulk_nodes>0?(double)bulk_leaves/bulk_nodes:0;
        /* tail decay rate: fit log(depth_count) vs d over the falling tail (d in [maxd/2, maxd-2]) */
        double sx=0,sy=0,sxx=0,sxy=0,n=0;
        for(int d=maxdepth/2; d<=maxdepth-2; d++){ if(depth_count[d]<=0)continue;
            double y=log((double)depth_count[d]); sx+=d;sy+=y;sxx+=(double)d*d;sxy+=d*y;n++; }
        double rate = (n>=3)? -(n*sxy-sx*sy)/(n*sxx-sx*sx) : 0;
        printf("  %-12llu %5.1f  %4.1f  %.4f           %4d     %.3f       %.4f%s\n",
            (unsigned long long)g,lP,L,beta,maxdepth,maxdepth/L,rate, capped?"  (cap)":"");
    }
    printf("\n  beta_leaf bounded below & L-stable => per-step extinction rate => survival ~ (1-beta)^n;\n");
    printf("  maxDepth/L bounded & tailRate ~ const => Pr(depth>=n) <= C e^{-gamma n} on bulk branches.\n");
    return 0;
}
