/*
 * residue_equidist.c -- congruence equidistribution of predecessors (sre_5 Route A)
 *
 * The deterministic killing is stronger (linear KL) than the random model (diffusive L^2).
 * Route A: is the per-generation offspring law the annealed p_b (predecessors equidistribute
 * across residue classes), and does the deficit path diffuse (Var(delta|n)~n => L^2) or not?
 *
 * Arithmetic: y mod 3 controls branching -- y==0 mod 3 has NO odd predecessor (LEAF);
 * y==1 mod 3 -> even-b preds; y==2 mod 3 -> odd-b preds.  So mod-3 equidistribution IS the
 * critical branching.  We measure per generation n (depth from peak P):
 *   - residue distribution y mod 3 (and the leaf rate = frac y==0 mod 3);
 *   - mean offspring, and Var(delta | n) vs n (diffusive ~n? sub-diffusive?);
 *   - offspring valuation law conditioned on y mod 8 (position dependence);
 *   - lag-1 autocorrelation of b along the deepest path (i.i.d.=>0).
 *
 * Compile: gcc -O3 -march=native -o residue_equidist residue_equidist.c -lm
 * Usage:   ./residue_equidist [gen1 ...]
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
#define BMAX 9

static double lP; static long nodes,capped; static int gmax;
static long mod3[DMAXP][3]; static long off_n[DMAXP]; static double dsum[DMAXP],d2sum[DMAXP]; static long dn[DMAXP];
static long offByRes[8][BMAX];                       /* offspring b by y mod 8 */
static int curp[DMAXP],spine[DMAXP],spinelen;

static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1&&s<200000){u128 t=3*x+1;while((t&1)==0)t>>=1;x=t;if(x>pk)pk=x;s++;} return pk; }

static void dfs(u128 y,int depth,u128 P){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    if(depth>gmax){gmax=depth;spinelen=depth;for(int i=0;i<depth;i++)spine[i]=curp[i];}
    double dl=log2((double)y)-lP;
    if(depth<DMAXP){ mod3[depth][(int)(y%3)]++; dsum[depth]+=dl; d2sum[depth]+=dl*dl; dn[depth]++; }
    int r8=(int)(y&7);
    u128 preds[BMAX]; int pb[BMAX]; int np=0;
    for(int b=1;b<BMAX;b++){ u128 num=((u128)1<<b)*y; u128 t=num-1; if(t%3!=0)continue; u128 x=t/3;
        if((x&1)==0)continue; if(x>=P)continue; if(x<FLOOR)continue; preds[np]=x;pb[np]=b;np++; }
    if(depth<DMAXP)off_n[depth]+=np;
    for(int i=0;i<np;i++) offByRes[r8][pb[i]]++;
    for(int i=0;i<np;i++){ if(depth<DMAXP)curp[depth]=pb[i]; dfs(preds[i],depth+1,P); if(capped)return; }
}

int main(int argc,char**argv){
    uint64_t defs[]={6649279ULL,96883183ULL,1200991791ULL,12235060455ULL};
    int ng=(argc>1)?argc-1:(int)(sizeof(defs)/sizeof(defs[0]));
    printf("residue_equidist: congruence equidistribution & deficit diffusion (Route A)\n\n");
    /* aggregate */
    long agmod3[DMAXP][3]; long agoff[DMAXP]; double agds[DMAXP],agd2[DMAXP]; long agdn[DMAXP]; long agRes[8][BMAX];
    memset(agmod3,0,sizeof agmod3);memset(agoff,0,sizeof agoff);memset(agds,0,sizeof agds);memset(agd2,0,sizeof agd2);memset(agdn,0,sizeof agdn);memset(agRes,0,sizeof agRes);
    double spAC=0; long spACn=0; long aggmax=0;
    for(int i=0;i<ng;i++){
        uint64_t g=(argc>1)?strtoull(argv[i+1],NULL,10):defs[i];
        u128 P=peak_of(g); lP=log2((double)P);
        nodes=0;capped=0;gmax=0;spinelen=0;
        memset(mod3,0,sizeof mod3);memset(off_n,0,sizeof off_n);memset(dsum,0,sizeof dsum);memset(d2sum,0,sizeof d2sum);memset(dn,0,sizeof dn);memset(offByRes,0,sizeof offByRes);
        dfs(P,0,P);
        for(int n=0;n<DMAXP;n++){for(int r=0;r<3;r++)agmod3[n][r]+=mod3[n][r];agoff[n]+=off_n[n];agds[n]+=dsum[n];agd2[n]+=d2sum[n];agdn[n]+=dn[n];}
        for(int r=0;r<8;r++)for(int b=0;b<BMAX;b++)agRes[r][b]+=offByRes[r][b];
        /* spine lag-1 autocorrelation */
        if(spinelen>10){ double m=0;for(int k=0;k<spinelen;k++)m+=spine[k];m/=spinelen;
            double c1=0,c0=0;for(int k=0;k<spinelen-1;k++){c1+=(spine[k]-m)*(spine[k+1]-m);}for(int k=0;k<spinelen;k++)c0+=(spine[k]-m)*(spine[k]-m);
            if(c0>0){spAC+=c1/c0;spACn++;} }
        if(gmax>aggmax)aggmax=gmax;
        printf("  gen %-12llu log2P=%.2f nodes=%ld%s maxdepth=%d\n",(unsigned long long)g,lP,nodes,capped?"*":"",gmax);
    }

    printf("\n== (1) residue y mod 3 per generation (0=>LEAF, 1=>even-b, 2=>odd-b) ==\n");
    printf("  gen n : "); for(int n=0;n<aggmax;n+=20) if(agdn[n]>2000)printf(" %4d",n); printf("\n");
    printf("  y==0%% : "); for(int n=0;n<aggmax;n+=20) if(agdn[n]>2000){long t=agmod3[n][0]+agmod3[n][1]+agmod3[n][2];printf(" %.2f",(double)agmod3[n][0]/t);} printf("\n");
    printf("  y==1%% : "); for(int n=0;n<aggmax;n+=20) if(agdn[n]>2000){long t=agmod3[n][0]+agmod3[n][1]+agmod3[n][2];printf(" %.2f",(double)agmod3[n][1]/t);} printf("\n");
    printf("  meanOff:"); for(int n=0;n<aggmax;n+=20) if(agdn[n]>2000)printf(" %.2f",(double)agoff[n]/agdn[n]); printf("\n");
    printf("  (~1/3 each, leaf-rate ~0.33, meanOff~1 stationary => predecessors equidistribute mod 3.)\n");

    printf("\n== (2) deficit diffusion: Var(delta | generation n) vs n ==\n");
    printf("  gen n   : "); for(int n=20;n<aggmax;n+=20) if(agdn[n]>2000)printf(" %5d",n); printf("\n");
    printf("  Var(d|n): "); for(int n=20;n<aggmax;n+=20) if(agdn[n]>2000){double m=agds[n]/agdn[n];double v=agd2[n]/agdn[n]-m*m;printf(" %5.1f",v);} printf("\n");
    printf("  Var/n   : "); for(int n=20;n<aggmax;n+=20) if(agdn[n]>2000){double m=agds[n]/agdn[n];double v=agd2[n]/agdn[n]-m*m;printf(" %5.2f",v/n);} printf("\n");
    printf("  (Var/n ~ const => diffusive (=> L^2 survival); Var saturates/sublinear => stronger cutoff.)\n");

    printf("\n== (3) offspring valuation law by y mod 8 (position dependence) ==\n");
    for(int r=1;r<8;r+=2){ long t=0;for(int b=0;b<BMAX;b++)t+=agRes[r][b]; if(t<1000)continue;
        printf("  y==%d mod8: ",r); for(int b=1;b<5;b++)printf("p_%d=%.3f ",b,(double)agRes[r][b]/t); printf("(meanOff over these nodes shown by edges)\n"); }
    printf("\n== (4) spine b-sequence lag-1 autocorrelation = %+.3f (0 => i.i.d.; <0 => anti-correlated)\n",spACn?spAC/spACn:0);
    return 0;
}
