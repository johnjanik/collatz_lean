/*
 * route_c.c -- inverse-branch operator domination & generation-size law (sre_5 Route C, sre_6)
 *
 * Part A (deterministic): generation sizes Z_n = #Gen_n of real peak trees; ratio Z_{n+1}/Z_n
 *   (critical ~1?), survival depth vs L collapse.
 * Part B (model operator, Route C): the inverse-branch operator with the equidistributed
 *   offspring law p_b acts on the strip coordinate z=-delta in [0,L] by
 *     (T f)(z) = sum_b p_b f(z - s_b),  s_b = b - log2 3,  killed (f=0) outside [0,L].
 *   Compute its top eigenvalue rho_L (power iteration) vs L, both untilted and at lambda*.
 *   The gap 1-rho_L decides the cutoff: ~1/L => extinction depth ~ L (LINEAR, matches data);
 *   ~1/L^2 => diffusive L^2.  AHZ killed-BRW theory says total progeny is finite; the gap
 *   scaling says how the depth grows.
 *
 * Compile: gcc -O3 -march=native -o route_c route_c.c -lm
 * Usage:   ./route_c [gen1 ...]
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
#define BN 8
static const double pb[BN]={0,0.334,0.290,0.181,0.100,0.053,0.028,0.014}; /* p_1..p_7 */

static double lP; static long nodes,capped; static int gmax; static long width[DMAXP];
static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1&&s<200000){u128 t=3*x+1;while((t&1)==0)t>>=1;x=t;if(x>pk)pk=x;s++;} return pk; }
static void dfs(u128 y,int depth,u128 P){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    if(depth>gmax)gmax=depth; if(depth<DMAXP)width[depth]++;
    for(int b=1;b<9;b++){u128 num=((u128)1<<b)*y;u128 t=num-1;if(t%3!=0)continue;u128 x=t/3;
        if((x&1)==0)continue;if(x>=P)continue;if(x<FLOOR)continue;dfs(x,depth+1,P);if(capped)return;}
}

/* model killed operator top eigenvalue on z in [0,L], tilt lambda */
static double rho_killed(double L,double lambda){
    int M=(int)(L/0.05); if(M<20)M=20; if(M>40000)M=40000; double h=L/M;
    double *f=malloc((M+2)*sizeof(double)),*g=malloc((M+2)*sizeof(double));
    for(int i=0;i<=M+1;i++)f[i]=sin(M_PI*(i+0.5)/(M+1));   /* positive initial */
    double tp[BN]; double Z=0; for(int b=1;b<BN;b++){tp[b]=pb[b]*exp(-lambda*(b-L3));Z+=tp[b];}
    double rho=1;
    for(int it=0;it<4000;it++){
        for(int i=0;i<=M+1;i++)g[i]=0;
        for(int i=0;i<M;i++){ double z=(i+0.5)*h; if(f[i]==0)continue;
            for(int b=1;b<BN;b++){ double zp=z-(b-L3); if(zp<0||zp>L)continue; int j=(int)(zp/h); if(j>=0&&j<M)g[j]+=tp[b]*f[i]; } }
        double num=0,den=0; for(int i=0;i<M;i++){num+=g[i]*g[i];den+=f[i]*f[i];}
        rho=sqrt(num/(den>0?den:1));
        double nrm=0; for(int i=0;i<M;i++)nrm+=g[i]*g[i]; nrm=sqrt(nrm>0?nrm:1);
        for(int i=0;i<M;i++)f[i]=g[i]/nrm;
    }
    free(f);free(g); return rho;
}

int main(int argc,char**argv){
    uint64_t defs[]={6649279ULL,96883183ULL,1200991791ULL,12235060455ULL};
    int ng=(argc>1)?argc-1:(int)(sizeof(defs)/sizeof(defs[0]));
    printf("route_c: inverse-branch operator domination + generation-size law\n");

    printf("\n== Part A: deterministic generation sizes Z_n of peak trees ==\n");
    printf("  generator      L     maxdep dep/L  geomean Z_{n+1}/Z_n (bulk)\n");
    for(int i=0;i<ng;i++){
        uint64_t g=(argc>1)?strtoull(argv[i+1],NULL,10):defs[i];
        u128 P=peak_of(g); lP=log2((double)P); double L=lP-12.0;
        nodes=0;capped=0;gmax=0;memset(width,0,sizeof width); dfs(P,0,P);
        int n0=(int)(L*0.5),n1=gmax-(int)(L*0.5); if(n1<=n0){n0=gmax/4;n1=3*gmax/4;}
        double s=0;int c=0; for(int n=n0;n<n1;n++)if(width[n]>0&&width[n+1]>0){s+=log((double)width[n+1]/width[n]);c++;}
        printf("  %-12llu  %5.1f  %5d  %5.2f   %.4f\n",(unsigned long long)g,L,gmax,gmax/L,c?exp(s/c):0);
    }
    printf("  (Z_{n+1}/Z_n ~ 1 over bulk => critical generation process, no exponential growth.)\n");

    printf("\n== Part B: model killed-operator top eigenvalue rho_L vs L (Route C) ==\n");
    printf("  drift tilts (lambda=0 drift+0.805, lambda*=1.545 drift-0.384) vs velocity-0 (lambda_min=0.626):\n");
    printf("  L    rho(l=0)  rho(l*=1.545)  rho(vel0=0.626) 1-rho_v0 (1-rho_v0)*L (1-rho_v0)*L^2\n");
    for(double L=10;L<=80.01;L+=10){
        double r0=rho_killed(L,0.0); double rs=rho_killed(L,1.545); double rv=rho_killed(L,0.626);
        printf("  %4.0f  %.5f   %.5f       %.5f       %.5f   %.3f      %.3f\n",
            L,r0,rs,rv,1-rv,(1-rv)*L,(1-rv)*L*L);
    }
    printf("  (1-rho)*L ~ const  => gap ~ 1/L  => LINEAR cutoff depth~L (matches data, stronger than\n");
    printf("  diffusive). (1-rho)*L^2 ~ const => gap ~ 1/L^2 => diffusive L^2.\n");
    printf("  Predicted extinction depth ~ 1/(1-rho_L); compare dep/L from Part A.\n");
    return 0;
}
