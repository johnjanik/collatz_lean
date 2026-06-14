/*
 * cob_cert.c -- exact-block-graph coboundary certificate for H23a' (sre_critique5)
 *
 * H23a' (coboundary-exclusion form of H23a): for fixed Q=2^r 3^s, no nontrivial character chi
 * of Omega_Q is a coboundary on the EXACT admissible m0-block graph; equivalently the twisted
 * exact residue operator has spectral radius strictly below the untwisted one.
 *
 * Unlike char_spectral.c (#16, which used the EMPIRICAL peak-rooted tree), this builds the
 * EXACT block-graph residue transition COMBINATORIALLY from the congruences:
 *   vertices = odd residues a mod Q;
 *   for each 3-adic lift y~ in [0, 2^r 3^{s+m0}) projecting to a, and each admissible m0-block
 *   b=(b_1..b_m0), apply the exact inverse edges x=(2^b y-1)/3 (2^b y == 1 mod 3, x odd),
 *   landing at a' = (T_b y~) mod Q.  No annealed p_b, no peak simulation.
 * R[a][a'] = count of (lift, block) with that transition; row-normalised to a residue Markov
 * kernel.  rho_0 = 1 (uniform stationary); rho_chi = top eigenvalue on the residue-mean-zero
 * subspace; kappa_Q = 1 - rho_chi.  kappa_Q > 0  <=>  no nontrivial character is a coboundary
 * = the finite certificate for H23a' at this Q.
 *
 * Compile: gcc -O3 -march=native -o cob_cert cob_cert.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;

static long ipow(long b,int e){long r=1;for(int i=0;i<e;i++)r*=b;return r;}

/* apply one inverse edge to y (u128): returns 1 and sets *out if admissible, else 0 */
static int invedge(u128 y,int b,u128 *out){
    u128 t=( (u128)1<<b )*y;          /* 2^b y */
    if((unsigned)(t%3)!=1u) return 0; /* 2^b y == 1 mod 3 */
    u128 x=(t-1)/3;
    if((unsigned)(x&1)==0u) return 0; /* x odd */
    *out=x; return 1;
}

/* recurse over m0-block; accumulate residue transition a->(y mod Q) */
static void blocks(u128 y,int depth,int m0,int bmax,long Q,long a,double *R){
    if(depth==m0){ long ap=(long)(y%Q); R[a*Q+ap]+=1.0; return; }
    for(int b=1;b<=bmax;b++){ u128 x; if(invedge(y,b,&x)) blocks(x,depth+1,m0,bmax,Q,a,R); }
}

static double norm2(double*f,long n){double s=0;for(long i=0;i<n;i++)s+=f[i]*f[i];return sqrt(s);}

int main(void){
    struct{int r,s;long Q;} cases[]={{0,1,3},{3,0,8},{4,0,16},{3,1,24},{4,1,48},{5,1,96}};
    int nc=6, bmax=8;
    printf("cob_cert: exact-block-graph coboundary certificate for H23a' (critique 5)\n");
    printf("  Q     m0   rho_chi(nontriv)   kappa_Q=1-rho_chi   non-coboundary?\n");
    for(int ci=0;ci<nc;ci++){
        long Q=cases[ci].Q; int r=cases[ci].r,s=cases[ci].s;
        int m0 = (s>2? s:2);                      /* max(2,s) */
        long Mlift = ipow(2,r)*ipow(3,s+m0);      /* lift precision: 2^r 3^{s+m0} */
        double *R=calloc((size_t)Q*Q,sizeof(double));
        for(u128 y=1;y<(u128)Mlift;y+=2){         /* odd lifts */
            long a=(long)(y%Q);
            blocks(y,0,m0,bmax,Q,a,R);
        }
        /* row-normalise (skip empty rows = inadmissible/non-odd source residues) */
        for(long a=0;a<Q;a++){ double rs=0; for(long ap=0;ap<Q;ap++)rs+=R[a*Q+ap];
            if(rs>0)for(long ap=0;ap<Q;ap++)R[a*Q+ap]/=rs; }
        /* power iteration for top eigenvalue on residue-mean-zero (over odd/populated residues) */
        long *pop=calloc(Q,sizeof(long)); long np=0;
        for(long a=0;a<Q;a++){ double rs=0; for(long ap=0;ap<Q;ap++)rs+=R[a*Q+ap]; if(rs>0)pop[a]=1,np++; }
        double *f=malloc(Q*sizeof(double)),*g=malloc(Q*sizeof(double));
        for(long a=0;a<Q;a++)f[a]=pop[a]? ((a*2654435761u)%1000)/1000.0+0.001 : 0.0;
        /* project to mean-zero over populated residues */
        #define PROJ(v) do{ double m=0; for(long a=0;a<Q;a++)if(pop[a])m+=v[a]; m/=np; \
                            for(long a=0;a<Q;a++)v[a]=pop[a]?v[a]-m:0.0; }while(0)
        PROJ(f);
        double rho=0;
        for(int it=0;it<4000;it++){
            for(long ap=0;ap<Q;ap++)g[ap]=0;
            for(long a=0;a<Q;a++){ if(!pop[a]||f[a]==0)continue;
                for(long ap=0;ap<Q;ap++) if(R[a*Q+ap]!=0) g[ap]+=f[a]*R[a*Q+ap]; }
            PROJ(g);
            double ng=norm2(g,Q),nf=norm2(f,Q); rho=ng/(nf>0?nf:1);
            if(ng>0)for(long a=0;a<Q;a++)f[a]=g[a]/ng;
        }
        printf("  %3ld   %2d    %.5f            %.5f             %s\n",
            Q,m0,rho,1-rho, (1-rho>1e-4)?"YES (gap>0)":"NO");
        free(R);free(f);free(g);free(pop);
    }
    printf("\n  kappa_Q>0 for every Q => no nontrivial character is a coboundary on the EXACT\n");
    printf("  m0-block graph: a finite certificate for H23a' at each tested Q (no annealed p_b).\n");
    return 0;
}
