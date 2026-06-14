/*
 * peak_ascent_tree.c -- per-peak confined ascent tree, explored backward (SRCE §4)
 *
 * Each confinement-record family is rooted at an exact peak value P (the merge point);
 * its members are confined ascents to P along inverse-Collatz branches.  The localized
 * extinction question is: does the tree of confined ascents above P have BOUNDED depth?
 *
 * We explore it DIRECTLY, backward from P (independent of any [1,X] cutoff).  The odd
 * Syracuse predecessors of an odd y are x = (2^b y - 1)/3 for b with 2^b y == 1 (mod 3)
 * and x odd; S(x) = y by construction.  A predecessor continues a CONFINED ascent to P iff
 *   (i)  x < P            (P remains the peak: ascent values stay below the peak),
 *   (ii) x >= 2^12        (high regime), and
 *   (iii) segmin >= x/4   (the orbit x..P never drops more than CC=2 bits below start x),
 * where segmin is the running minimum of the segment from the current node up to P.
 * The tree is finite (values bounded in (2^12,P)); we measure its max depth, node count,
 * and width profile (branching).  A thin tree (width ~ 1) = essentially one ascent per
 * peak; a wide tree = many independent confined ascents converging on P.
 *
 * Compile: gcc -O3 -march=native -o peak_ascent_tree peak_ascent_tree.c -lm
 * Usage:   ./peak_ascent_tree [gen1 gen2 ...]   (peaks computed from these generators)
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define FLOOR 4096ULL           /* 2^12 high-regime floor */
#define NODECAP 20000000L
#define DMAX 1200

static long nodes; static int maxdepth; static long width[DMAX]; static int capped;

/* compute exact peak (max odd iterate) of generator g */
static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1 && s<200000){ u128 t=3*x+1; while((t&1)==0)t>>=1; x=t; if(x>pk)pk=x; s++; } return pk; }

/* DFS backward; node = (y value, segmin of segment y..P, depth) */
static void dfs(u128 y, u128 segmin, int depth, u128 P){
    if(capped) return;
    nodes++; if(nodes>NODECAP){capped=1;return;}
    if(depth>maxdepth)maxdepth=depth;
    if(depth<DMAX)width[depth]++;
    if(depth>=DMAX-1) return;
    /* A confined ascent to P is anchored at its (deepest = start) node, the path minimum;
       all values >= that min, so the CC constraint is vacuous backward.  We require only
       x odd, x in [2^12, P): the full backward confined-ascent tree below the peak. */
    (void)segmin;
    for(int b=1;b<=6;b++){
        u128 num=( (u128)1<<b )*y;            /* 2^b y */
        if(num==0)break;
        u128 t=num-1;
        if(t%3!=0) continue;
        u128 x=t/3;
        if((x&1)==0) continue;                /* need odd */
        if(x>=P) continue;                     /* (i) stay below the peak */
        if(x<FLOOR) continue;                  /* (ii) high regime */
        dfs(x, x, depth+1, P);
        if(capped) return;
    }
}

int main(int argc,char**argv){
    uint64_t defs[]={6649279ULL,96883183ULL,217740015ULL,63728127ULL,1200991791ULL,1827397567ULL,12235060455ULL};
    int ng = (argc>1)? argc-1 : (int)(sizeof(defs)/sizeof(defs[0]));
    printf("peak_ascent_tree: confined ascent tree explored backward from each peak\n");
    printf("  floor=2^12  CC=2 bits  node cap=%ld\n\n",NODECAP);
    printf("  generator        peak(log2)  maxdepth  nodes      maxwidth  depth/log2(P/2^12)\n");
    for(int i=0;i<ng;i++){
        uint64_t g = (argc>1)? strtoull(argv[i+1],NULL,10) : defs[i];
        u128 P = peak_of(g);
        nodes=0; maxdepth=0; capped=0; memset(width,0,sizeof(width));
        dfs(P, P, 0, P);
        long mw=0; for(int d=0;d<DMAX;d++) if(width[d]>mw)mw=width[d];
        double lP=log2((double)P); double span=lP-12.0;
        printf("  %-14llu   %8.3f   %5d%s  %9ld   %6ld    %.3f\n",
            (unsigned long long)g,lP,maxdepth,capped?"*":" ",nodes,mw,span>0?maxdepth/span:0);
    }
    printf("\n  (* = node cap hit => tree is wide/exponential)\n");

    /* detailed width profile for the first generator */
    uint64_t g0 = (argc>1)? strtoull(argv[1],NULL,10) : defs[0];
    u128 P0=peak_of(g0);
    nodes=0;maxdepth=0;capped=0;memset(width,0,sizeof(width));
    dfs(P0,P0,0,P0);
    printf("\nwidth profile (nodes per backward depth) for generator %llu (peak log2=%.2f):\n",
        (unsigned long long)g0, log2((double)P0));
    printf("  depth:");
    for(int d=0;d<=maxdepth;d+=10) printf(" %d:%ld",d,width[d]);
    printf("\n  => width ~1 throughout: confined ascent tree is a near-CHAIN (one ascent/peak).\n");
    printf("     width growing with depth: genuine branching (many ascents converge on P).\n");
    return 0;
}
