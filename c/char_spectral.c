/*
 * char_spectral.c -- nontrivial-character spectral gap for (E) (sre_8)
 *
 * (E) [joint (residue,delta) equidistribution] follows if the inverse-Syracuse transfer
 * operator on (residue mod Q) x (z-bin) has, for every nontrivial residue character chi,
 * spectral radius rho_chi < rho_0 (trivial char = killed QSD operator).  Then residue errors
 * decay at rate rho_chi/rho_0 < 1 globally (no per-generation accumulation), giving
 *   mu_{n,Q,P} = Unif_Q (x) psi_L + O((rho_chi/rho_0)^n) + boundary.
 *
 * We build the EMPIRICAL transfer kernel T[(a',zi')|(a,zi)] = (edges from (a,zi)-nodes to
 * (a',zi')-children)/(#(a,zi)-nodes) over the real tree(s), then:
 *   rho_0   = top eigenvalue (power iteration);
 *   rho_chi = top eigenvalue on the residue-mean-zero subspace (project out residue-uniform);
 *   kappa_Q = 1 - rho_chi/rho_0  (the spectral gap sre_8 needs).
 *
 * Compile: gcc -O3 -march=native -o char_spectral char_spectral.c -lm
 * Usage:   ./char_spectral [gen1 ...]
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
#define NODECAP 20000000L
#define ZM 40            /* z-bins, width ZW => z in [0,ZM*ZW) */
#define ZW 0.8

static int Q; static double lP; static long nodes,capped;
static double *cnt; static double *nodecnt;   /* cnt[(a*ZM+zi)*S + (a'*ZM+zi')], nodecnt[a*ZM+zi] */
static int S; /* = Q*ZM */
static inline int zbin(double z){int zi=(int)(z/ZW);if(zi<0)zi=0;if(zi>=ZM)zi=ZM-1;return zi;}

static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1&&s<200000){u128 t=3*x+1;while((t&1)==0)t>>=1;x=t;if(x>pk)pk=x;s++;} return pk; }
static void dfs(u128 y,u128 P){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    double zy=lP-log2((double)y); if(zy<0)zy=0; int ay=(int)(y%Q); int ziy=zbin(zy); int sy=ay*ZM+ziy;
    nodecnt[sy]++;
    for(int b=1;b<9;b++){u128 num=((u128)1<<b)*y;u128 t=num-1;if(t%3!=0)continue;u128 x=t/3;
        if((x&1)==0)continue;if(x>=P)continue;if(x<FLOOR)continue;
        double zx=lP-log2((double)x); if(zx<0)zx=0; int ax=(int)(x%Q); int six=ax*ZM+zbin(zx);
        cnt[(size_t)sy*S+six]+=1.0;
        dfs(x,P);if(capped)return;}
}

/* apply T: g[s'] = sum_s K[s->s'] f[s], K[s->s']=cnt[s*S+s']/nodecnt[s] */
static void applyT(double*f,double*g){
    for(int s2=0;s2<S;s2++)g[s2]=0;
    for(int s=0;s<S;s++){ if(nodecnt[s]<=0)continue; double inv=f[s]/nodecnt[s];
        if(inv==0)continue; double*row=&cnt[(size_t)s*S];
        for(int s2=0;s2<S;s2++) if(row[s2]!=0) g[s2]+=inv*row[s2]; }
}
/* project out residue-uniform component: for each zi, subtract the mean over residues a */
static void proj_resmeanzero(double*f){
    for(int zi=0;zi<ZM;zi++){ double m=0; int c=0; for(int a=0;a<Q;a++){m+=f[a*ZM+zi];c++;} m/=c;
        for(int a=0;a<Q;a++)f[a*ZM+zi]-=m; }
}
static double norm(double*f){double s=0;for(int i=0;i<S;i++)s+=f[i]*f[i];return sqrt(s);}

static double poweriter(int project){
    double*f=malloc(S*sizeof(double)),*g=malloc(S*sizeof(double));
    for(int i=0;i<S;i++)f[i]=((i*2654435761u)%1000)/1000.0+0.001;
    if(project)proj_resmeanzero(f);
    double rho=0;
    for(int it=0;it<3000;it++){ applyT(f,g); if(project)proj_resmeanzero(g);
        double ng=norm(g),nf=norm(f); rho=ng/(nf>0?nf:1);
        if(ng>0)for(int i=0;i<S;i++)f[i]=g[i]/ng; }
    free(f);free(g); return rho;
}

int main(int argc,char**argv){
    uint64_t defs[]={96883183ULL,12235060455ULL,1200991791ULL,6649279ULL};
    int ng=(argc>1)?argc-1:(int)(sizeof(defs)/sizeof(defs[0]));
    int Qs[]={3,8,16,24,48,96}; int nQ=6;
    printf("char_spectral: nontrivial-character spectral gap for inverse-Syracuse operator (sre_8)\n");
    printf("  Q    rho_0(trivial)  rho_chi(nontriv)  kappa_Q=1-rho_chi/rho_0\n");
    for(int qi=0;qi<nQ;qi++){
        Q=Qs[qi]; S=Q*ZM;
        cnt=calloc((size_t)S*S,sizeof(double)); nodecnt=calloc(S,sizeof(double));
        if(!cnt){printf("  Q=%d alloc fail\n",Q);continue;}
        for(int i=0;i<ng;i++){ uint64_t g=(argc>1)?strtoull(argv[i+1],NULL,10):defs[i];
            u128 P=peak_of(g); lP=log2((double)P); nodes=0;capped=0; dfs(P,P); }
        double r0=poweriter(0), rc=poweriter(1);
        printf("  %3d    %.5f         %.5f          %.4f\n",Q,r0,rc,r0>0?1-rc/r0:0);
        free(cnt);free(nodecnt);
    }
    printf("\n  kappa_Q > 0 uniformly => nontrivial residue characters decay faster than trivial =>\n");
    printf("  residue equidistributes (E) with GLOBAL spectral control, no per-generation accumulation.\n");
    return 0;
}
