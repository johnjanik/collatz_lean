/*
 * derivative_martingale.c -- Dirichlet-corrected derivative martingale test (sre_5)
 *
 * sre_5 Prop 3: on the killed strip delta in [-L,0] (L=log2(P/2^12)), with z=-delta in
 * [0,L] and tilt lambda, test the per-generation functionals
 *   W_n   = sum_{|u|=n} e^{lambda z(u)}                 (additive martingale, lambda)
 *   Dz_n  = sum z(u) e^{lambda z(u)}                    (raw derivative martingale)
 *   Zsin_n= sum sin(pi z/L) e^{lambda z(u)}             (Dirichlet principal eigenfunction)
 *   Zpar_n= sum z(L-z) e^{lambda z(u)}                  (parabolic boundary factor)
 * The Dirichlet-corrected ones vanish at both barriers.  The decisive test: does
 *   Z_{n+1}/Z_n < 1  generation-by-generation (a deterministic super-rank)?
 * Also report depth/L and depth/L^2 to decide the cutoff scaling (linear vs diffusive).
 *
 * Compile: gcc -O3 -march=native -o derivative_martingale derivative_martingale.c -lm
 * Usage:   ./derivative_martingale [lambda] [gen1 ...]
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

static double LAM,Lstrip,lP; static long nodes,capped;
static double W[DMAXP],Dz[DMAXP],Zsin[DMAXP],Zpar[DMAXP]; static long width[DMAXP]; static int gmax;

static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1&&s<200000){u128 t=3*x+1;while((t&1)==0)t>>=1;x=t;if(x>pk)pk=x;s++;} return pk; }

static void dfs(u128 y,int depth,u128 P){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    if(depth>gmax)gmax=depth;
    double z=lP-log2((double)y); if(z<0)z=0; double e=exp(LAM*z);
    if(depth<DMAXP){ width[depth]++; W[depth]+=e; Dz[depth]+=z*e;
        double s=sin(M_PI*z/Lstrip); if(s<0)s=0; Zsin[depth]+=s*e; Zpar[depth]+=z*(Lstrip-z)*e; }
    for(int b=1;b<9;b++){ u128 num=((u128)1<<b)*y; u128 t=num-1; if(t%3!=0)continue; u128 x=t/3;
        if((x&1)==0)continue; if(x>=P)continue; if(x<FLOOR)continue; dfs(x,depth+1,P); if(capped)return; }
}

/* geometric-mean per-generation ratio of F over bulk [n0,n1] */
static double ratio(double*F,int n0,int n1){ double s=0; int c=0;
    for(int n=n0;n<n1;n++) if(F[n]>0&&F[n+1]>0){ s+=log(F[n+1]/F[n]); c++; } return c?exp(s/c):0; }

int main(int argc,char**argv){
    LAM=(argc>1)?atof(argv[1]):1.545;
    uint64_t defs[]={6649279ULL,96883183ULL,217740015ULL,1200991791ULL,12235060455ULL};
    int off=(argc>1)?1:0; int ng=(argc>2)?argc-2:(int)(sizeof(defs)/sizeof(defs[0]));
    printf("derivative_martingale: lambda=%.3f (lambda*=1.545, lambda_min=0.626)\n",LAM);
    printf("  per-generation geometric-mean ratio F_{n+1}/F_n over bulk (excl. boundary layers)\n");
    printf("  generator      log2P    L     maxdep  dep/L  dep/L^2 | W(add) Dz(deriv) Zsin(Dir) Zpar\n");
    for(int i=0;i<ng;i++){
        uint64_t g=(argc>2)?strtoull(argv[i+1+off],NULL,10):defs[i];
        u128 P=peak_of(g); lP=log2((double)P); Lstrip=lP-12.0;
        nodes=0;capped=0;gmax=0;
        memset(W,0,sizeof W);memset(Dz,0,sizeof Dz);memset(Zsin,0,sizeof Zsin);memset(Zpar,0,sizeof Zpar);memset(width,0,sizeof width);
        dfs(P,0,P);
        int bl=(int)(Lstrip*0.5); if(bl<3)bl=3; int n0=bl,n1=gmax-bl; if(n1<=n0){n0=gmax/4;n1=3*gmax/4;}
        double rW=ratio(W,n0,n1),rDz=ratio(Dz,n0,n1),rSin=ratio(Zsin,n0,n1),rPar=ratio(Zpar,n0,n1);
        printf("  %-12llu  %6.2f %5.1f  %5d  %5.2f  %6.3f | %5.3f  %5.3f    %5.3f    %5.3f\n",
            (unsigned long long)g,lP,Lstrip,gmax,gmax/Lstrip,gmax/(Lstrip*Lstrip),rW,rDz,rSin,rPar);
    }
    printf("\n  ratio<1 = contracting super-rank (extinction vehicle); ~1 = martingale; >1 = grows.\n");
    printf("  dep/L roughly constant (not dep/L^2) => LINEAR cutoff: deterministic constraint stronger\n");
    printf("  than zero-drift diffusive (L^2) random BRW survival.\n");

    /* detailed generation profile for the first peak */
    uint64_t g0=(argc>2)?strtoull(argv[1+off],NULL,10):defs[0];
    u128 P0=peak_of(g0); lP=log2((double)P0); Lstrip=lP-12.0;
    nodes=0;capped=0;gmax=0;
    memset(W,0,sizeof W);memset(Dz,0,sizeof Dz);memset(Zsin,0,sizeof Zsin);memset(Zpar,0,sizeof Zpar);memset(width,0,sizeof width);
    dfs(P0,0,P0);
    printf("\ngeneration profile (gen %llu, L=%.1f): n, width, Zsin_n (Dirichlet derivative mart):\n",
        (unsigned long long)g0,Lstrip);
    printf("   n :"); for(int n=0;n<=gmax;n+=20)printf(" %4d",n); printf("\n");
    printf("  wid:"); for(int n=0;n<=gmax;n+=20)printf(" %4ld",width[n]); printf("\n");
    printf("  Zsn:"); for(int n=0;n<=gmax;n+=20)printf(" %4.1e",Zsin[n]); printf("\n");
    return 0;
}
