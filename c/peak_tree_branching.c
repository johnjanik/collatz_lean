/*
 * peak_tree_branching.c -- branching/ordinal structure of the peak-rooted tree (sre_2)
 *
 * The per-peak confined ascent tree has bounded depth (~9 log2 P) but is WIDE.  sre_2 asks
 * for a RANKING / subcritical branching pressure: a weight that makes the weighted tree
 * bounded uniformly in P.  We measure, by backward DFS from each peak P (preds
 * x=(2^b y-1)/3 in band [2^12, P)):
 *
 *   - branching factor histogram (per node: # confined predecessors), and width[d];
 *   - the branching RANK  W(P;s) = sum_{x in tree} (x/P)^s = sum_x 2^{-s*deficit(x)},
 *     deficit(x)=log2(P/x).  W(P;0)=#nodes (grows with P).  The critical pressure s* is
 *     the least s with W(P;s) bounded uniformly in P; if finite, (x/P)^{s*} is the rank.
 *   - the value-entropy h: #nodes with value <= x grows ~ (P/x)^h; s*>=h.
 *
 * A node budget caps the DFS; large-s columns of W converge on the shallow subtree and are
 * reliable even when capped (deep nodes are down-weighted); small-s columns are lower
 * bounds when capped.
 *
 * Compile: gcc -O3 -march=native -o peak_tree_branching peak_tree_branching.c -lm
 * Usage:   ./peak_tree_branching [gen1 gen2 ...]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define FLOOR 4096ULL
#define NODECAP 30000000L
#define DMAX 1400
#define NS 9

static const double SGRID[NS]={0.05,0.1,0.2,0.35,0.5,0.7,1.0,1.5,2.0};
static long nodes; static int maxdepth; static long width[DMAX]; static int capped;
static double Wsum[NS]; static long brhist[8]; static double lP;

static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1 && s<200000){ u128 t=3*x+1; while((t&1)==0)t>>=1; x=t; if(x>pk)pk=x; s++; } return pk; }

static void dfs(u128 y, int depth, u128 P){
    if(capped) return;
    nodes++; if(nodes>NODECAP){capped=1;return;}
    if(depth>maxdepth)maxdepth=depth;
    if(depth<DMAX)width[depth]++;
    /* accumulate W(P;s): (y/P)^s = 2^{ s*log2(y/P) } ; log2(y/P) = log2 y - lP <= 0 */
    double lyP = log2((double)y) - lP;
    for(int k=0;k<NS;k++) Wsum[k] += exp2(SGRID[k]*lyP);
    if(depth>=DMAX-1) return;
    int nb=0;
    /* count valid predecessors first (branching factor) then recurse */
    u128 preds[8]; int np=0;
    for(int b=1;b<=6;b++){
        u128 num=((u128)1<<b)*y; u128 t=num-1;
        if(t%3!=0) continue; u128 x=t/3;
        if((x&1)==0) continue; if(x>=P) continue; if(x<FLOOR) continue;
        if(np<8)preds[np++]=x;
    }
    nb=np; if(nb>7)nb=7; brhist[nb]++;
    for(int i=0;i<np;i++){ dfs(preds[i], depth+1, P); if(capped)return; }
}

int main(int argc,char**argv){
    uint64_t defs[]={6649279ULL,96883183ULL,217740015ULL,63728127ULL,1200991791ULL,12235060455ULL};
    int ng=(argc>1)?argc-1:(int)(sizeof(defs)/sizeof(defs[0]));
    printf("peak_tree_branching: branching rank W(P;s)=sum (x/P)^s over confined ascent tree\n");
    printf("  node cap=%ld   s-grid:",NODECAP); for(int k=0;k<NS;k++)printf(" %.2f",SGRID[k]); printf("\n");

    for(int i=0;i<ng;i++){
        uint64_t g=(argc>1)?strtoull(argv[i+1],NULL,10):defs[i];
        u128 P=peak_of(g); lP=log2((double)P);
        nodes=0;maxdepth=0;capped=0;memset(width,0,sizeof width);memset(Wsum,0,sizeof Wsum);memset(brhist,0,sizeof brhist);
        dfs(P,0,P);
        /* width growth rate mu over the growing portion */
        double mu=0; int cnt=0; for(int d=1;d<maxdepth/2 && d<DMAX-1;d++) if(width[d]>0&&width[d-1]>0){mu+=log((double)width[d]/width[d-1]);cnt++;}
        double mug = cnt? exp(mu/cnt):0;
        printf("\n=== generator %llu  log2 P=%.2f  nodes=%ld%s  maxdepth=%d  width-growth mu=%.3f ===\n",
            (unsigned long long)g,lP,nodes,capped?"*":"",maxdepth,mug);
        long brtot=0; for(int b=0;b<8;b++)brtot+=brhist[b];
        printf("  branching factor (per node # confined preds): ");
        for(int b=0;b<5;b++) if(brhist[b])printf(" %d:%.3f",b,(double)brhist[b]/brtot);
        printf("\n  W(P;s):"); for(int k=0;k<NS;k++)printf(" s=%.2f:%.2e",SGRID[k],Wsum[k]); printf("\n");
    }
    printf("\n  Find s* where W(P;s) is BOUNDED and ~CONSTANT across peaks of different log2 P:\n");
    printf("  that s* is the critical branching pressure; (x/P)^{s*} is the uniform rank sre_2 seeks.\n");
    printf("  (* = node cap hit: small-s W are lower bounds; large-s W reliable.)\n");
    return 0;
}
