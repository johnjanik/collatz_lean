/*
 * bulk_accessibility.c -- Step C certificate for H23a (sre_critique8)
 *
 * Critique 8: H23a reduces to UNIFORM BULK COLLISION-ACCESSIBILITY. cob_cert.c tested the
 * COMPLETE-FIBER model (all lifts enumerated). Here we test the EXACT deterministic generation:
 * build the m0-block graph from the ACTUAL confined inverse-Syracuse tree rooted at a peak P,
 * restricted to the QSD bulk window B_Q=[z-,z+], and check across increasing L whether
 *   (1) the exact bulk residue graph is strongly connected (irreducible);
 *   (2) the (1,2)/(2,1) collision blocks are ACCESSIBLE from every bulk residue class, staying
 *       in bulk, with comparable weights (w(1,2)/w(2,1));
 *   (3) the residue gap kappa_Q = 1 - rho_chi on the EXACT bulk m0-block operator is > 0 and
 *       STABLE in L (the gap survives in the exact bulk, uniformly);
 *   (4) the colliding-block weight lower bound alpha_Q is stable in L.
 * This is the exact bulk cycle certificate (NOT the complete-fiber model).
 *
 * Compile: gcc -O3 -march=native -o bulk_accessibility bulk_accessibility.c -lm
 * Usage:   ./bulk_accessibility [gen ...]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define FLOOR 4096ULL
#define NODECAP 8000000L
#define ZLO 1.0
#define ZHI 15.0           /* bulk window B_Q = [1,15] in z=log2(P/y) */

static int Q; static double lP; static long nodes,capped;
static double *R;          /* R[a*Q+a'] exact-bulk m0=2 block residue transition (counts) */
static double w12,w21;     /* colliding-block weights in bulk */
/* per-parity collision accessibility: each collision member from its ADMISSIBLE parity
   (y==2 mod3 -> b1=1 odd ok -> (1,2); y==1 mod3 -> b1=2 even ok -> (2,1)). Nodewise "both" is
   parity-FORBIDDEN, so we test each member from its own parity class. */
static long ny1,ny1_has21, ny2,ny2_has12;

static inline int inbulk(double z){ return z>=ZLO && z<=ZHI; }
static u128 peak_of(uint64_t g){ u128 x=g,pk=g;int s=0;
    while(x!=1&&s<200000){u128 t=3*x+1;while((t&1)==0)t>>=1;x=t;if(x>pk)pk=x;s++;}return pk; }

/* one inverse edge with given b; returns 1 & sets *out if admissible */
static int edge(u128 y,int b,u128 P,u128*out){
    u128 t=((u128)1<<b)*y; if((unsigned)(t%3)!=1u)return 0; u128 x=(t-1)/3;
    if((x&1)==0)return 0; if(x>=P)return 0; if(x<FLOOR)return 0; *out=x; return 1;
}
static inline double zof(u128 y){ return lP-log2((double)y); }

/* DFS whole tree; at each bulk node do local 2-block accounting */
static void dfs(u128 y,u128 P){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    double zy=zof(y);
    if(inbulk(zy)){
        int ay=(int)(y%Q); int r3=(int)(y%3);
        int has12=0,has21=0;
        for(int b1=1;b1<9;b1++){ u128 x1; if(!edge(y,b1,P,&x1))continue; if(!inbulk(zof(x1)))continue;
            for(int b2=1;b2<9;b2++){ u128 x2; if(!edge(x1,b2,P,&x2))continue; if(!inbulk(zof(x2)))continue;
                int ax2=(int)(x2%Q); R[ay*Q+ax2]+=1.0;
                if(b1==1&&b2==2){w12+=1;has12=1;}
                if(b1==2&&b2==1){w21+=1;has21=1;}
            }
        }
        if(r3==2){ ny2++; if(has12)ny2_has12++; }   /* (1,2) admissible from y==2 mod3 */
        if(r3==1){ ny1++; if(has21)ny1_has21++; }   /* (2,1) admissible from y==1 mod3 */
    }
    for(int b=1;b<9;b++){u128 x; if(edge(y,b,P,&x)) dfs(x,P); if(capped)return;}
}

static double n2(double*f,int n){double s=0;for(int i=0;i<n;i++)s+=f[i]*f[i];return sqrt(s);}

/* residue gap on the recurrent core; also largest SCC size, #populated, weight lower bound alpha */
static double kappa_bulk(int*sccsize,int*npop,double*alpha){
    double *Rn=malloc((size_t)Q*Q*sizeof(double)); int *pop=calloc(Q,sizeof(int)); int np=0;
    for(int a=0;a<Q;a++){double rs=0;for(int b=0;b<Q;b++)rs+=R[a*Q+b];
        if(rs>0){pop[a]=1;np++;for(int b=0;b<Q;b++)Rn[a*Q+b]=R[a*Q+b]/rs;} else for(int b=0;b<Q;b++)Rn[a*Q+b]=0;}
    *npop=np;
    /* transitive closure (Floyd-Warshall) on support */
    char *reach=calloc((size_t)Q*Q,1);
    for(int a=0;a<Q;a++){reach[a*Q+a]=1;for(int b=0;b<Q;b++)if(R[a*Q+b]>0)reach[a*Q+b]=1;}
    for(int k=0;k<Q;k++)for(int a=0;a<Q;a++)if(reach[a*Q+k])for(int b=0;b<Q;b++)if(reach[k*Q+b])reach[a*Q+b]=1;
    /* largest SCC among populated */
    int best=0,bestroot=-1; int *scc=calloc(Q,sizeof(int));
    for(int a=0;a<Q;a++){ if(!pop[a])continue; int c=0; for(int b=0;b<Q;b++)if(pop[b]&&reach[a*Q+b]&&reach[b*Q+a]){scc[b]=1;c++;}
        if(c>best){best=c;bestroot=a;} for(int b=0;b<Q;b++)scc[b]=0; }
    *sccsize=best;
    /* mark the largest SCC */
    int *inC=calloc(Q,sizeof(int)); int nc=0;
    if(bestroot>=0)for(int b=0;b<Q;b++)if(pop[b]&&reach[bestroot*Q+b]&&reach[b*Q+bestroot]){inC[b]=1;nc++;}
    /* alpha = min nonzero row-normalised weight within the SCC */
    double amin=1.0; for(int a=0;a<Q;a++)if(inC[a])for(int b=0;b<Q;b++)if(inC[b]&&Rn[a*Q+b]>0&&Rn[a*Q+b]<amin)amin=Rn[a*Q+b];
    *alpha=(nc>0)?amin:0;
    /* gap: power-iterate on residue-mean-zero over the SCC */
    double *f=malloc(Q*sizeof(double)),*g=malloc(Q*sizeof(double));
    for(int a=0;a<Q;a++)f[a]=inC[a]?((a*2654435761u)%1000)/1000.0+0.001:0;
    #define PRJ(v) do{double m=0;int cc=0;for(int a=0;a<Q;a++)if(inC[a]){m+=v[a];cc++;}if(cc)m/=cc;for(int a=0;a<Q;a++)v[a]=inC[a]?v[a]-m:0;}while(0)
    PRJ(f); double rho=0;
    for(int it=0;it<3000;it++){ for(int b=0;b<Q;b++)g[b]=0;
        for(int a=0;a<Q;a++){if(!inC[a]||f[a]==0)continue;for(int b=0;b<Q;b++)if(inC[b]&&Rn[a*Q+b]!=0)g[b]+=f[a]*Rn[a*Q+b];}
        PRJ(g); double ng=n2(g,Q),nf=n2(f,Q); rho=ng/(nf>0?nf:1); if(ng>0)for(int a=0;a<Q;a++)f[a]=g[a]/ng; }
    free(Rn);free(pop);free(reach);free(scc);free(inC);free(f);free(g); return 1-rho;
}

int main(int argc,char**argv){
    uint64_t defs[]={4255ULL,63728127ULL,6649279ULL,1200991791ULL,96883183ULL,12235060455ULL};
    int ng=(argc>1)?argc-1:6;
    int Qs[]={8,24};
    printf("bulk_accessibility: Step C certificate -- EXACT deterministic bulk (critique 8)\n");
    printf("bulk window z in [%.0f,%.0f]; m0=2 blocks; collision (1,2)/(2,1)\n\n",ZLO,ZHI);
    for(int qi=0;qi<2;qi++){ Q=Qs[qi];
      printf("=== Q=%d ===\n",Q);
      printf("  gen           log2P  kappa_bulk  SCC/pop  perParityColl  alpha_Q  w(1,2)/w(2,1)\n");
      for(int i=0;i<ng;i++){ uint64_t g=(argc>1)?strtoull(argv[i+1],NULL,10):defs[i];
        u128 P=peak_of(g); lP=log2((double)P);
        R=calloc((size_t)Q*Q,sizeof(double));
        w12=w21=0; ny1=ny1_has21=ny2=ny2_has12=0; nodes=0;capped=0; dfs(P,P);
        int sccsize,npop; double alpha; double kap=kappa_bulk(&sccsize,&npop,&alpha);
        double acc12=ny2>0?(double)ny2_has12/ny2:0, acc21=ny1>0?(double)ny1_has21/ny1:0;
        double minacc=acc12<acc21?acc12:acc21;
        printf("  %-13llu %5.1f   %.4f      %2d/%-2d    %.3f          %.4f   %.3f%s\n",
            (unsigned long long)g,lP,kap, sccsize,npop, minacc, alpha, w21>0?w12/w21:0,
            capped?"  (cap)":"");
        free(R);
      }
      printf("\n");
    }
    printf("Step C: kappa_bulk>0 & STABLE in L, SCC = recurrent core (leaves x==0 mod3 excluded),\n");
    printf("perParityColl = min(frac y==2 mod3 with (1,2) in bulk, frac y==1 mod3 with (2,1) in bulk)\n");
    printf("[each collision member from its ADMISSIBLE parity; nodewise 'both' is parity-forbidden],\n");
    printf("alpha_Q = min recurrent-core transition weight. All L-stable => exact primitive bulk\n");
    printf("component contains the killing cycles with L-uniform weights (the Step C certificate).\n");
    return 0;
}
