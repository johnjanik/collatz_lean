/*
 * lift_survivor.c — dangerous-cell lift tree + survivor entropy (notes_3 #6,#13)
 *
 * LIFT TREE: build danger maps (E[v2|cell] < log2 3) at scales 3^k and 3^{k+1}
 * from real orbits n<=N.  Each cell (a,b) at scale 3^k has 9 lifts at 3^{k+1}:
 * (a + i*3^k, b + j*3^k) mod 3^{k+1}, i,j in {0,1,2}.  Count dangerous lifts
 * l(c).  If mean l(c) < 1 the dangerous set is subcritical under refinement:
 * dangerous cells dilute, so an infinite dangerous branch in the inverse limit
 * requires a measure-zero special path (a route toward non-shadowing).
 *
 * SURVIVOR ENTROPY: enumerate odd residues x mod 2^M; count survivors of length
 * m -- residues whose first m odd-step partial sums stay below equilibrium
 * (D_j <= j*log2 3 for all j<=m, "soft danger") and the hard-danger survivors
 * (all b_i=1).  #surv(m) ~ lambda^m; report lambda (= e^{-rate}).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o lift_survivor lift_survivor.c -lm
 * Usage:   ./lift_survivor [N] [k]   (default N=2e8, k=4; builds scales k and k+1)
 */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>

static const double LOG2_3=1.5849625007211561815;
static inline int ipow3(int k){int p=1;while(k--)p*=3;return p;}
typedef struct{uint64_t s,c;}cell_t;

static void danger_map(uint64_t N,int scale,cell_t*G){
    int nth=omp_get_max_threads();int64_t nc=(int64_t)scale*scale;
    cell_t**gr=malloc(nth*sizeof(cell_t*));for(int t=0;t<nth;t++)gr[t]=calloc(nc,sizeof(cell_t));
    #pragma omp parallel
    {cell_t*g=gr[omp_get_thread_num()];
     #pragma omp for schedule(static)
     for(uint64_t n=1;n<=N;n++){unsigned __int128 x=n;int nu2=0,nu3=0;
        while((x&1u)==0){x>>=1;nu2++;}
        while(x!=1){x=3u*x+1u;int b=0;while((x&1u)==0){x>>=1;b++;}
            int c=(nu2%scale)*scale+(nu3%scale);g[c].s+=b;g[c].c++;nu2+=b;nu3++;if(nu3>100000)break;}}}
    for(int t=0;t<nth;t++){for(int64_t c=0;c<nc;c++){G[c].s+=gr[t][c].s;G[c].c+=gr[t][c].c;}free(gr[t]);}
    free(gr);
}

int main(int argc,char**argv){
    uint64_t N=(argc>1)?strtoull(argv[1],NULL,10):200000000ULL;
    int k=(argc>2)?atoi(argv[2]):4;
    int sk=ipow3(k),sk1=ipow3(k+1);
    printf("lift_survivor: N=%llu  scales 3^%d=%d and 3^%d=%d\n",(unsigned long long)N,k,sk,k+1,sk1);

    cell_t*Gk=calloc((int64_t)sk*sk,sizeof(cell_t));
    cell_t*Gk1=calloc((int64_t)sk1*sk1,sizeof(cell_t));
    danger_map(N,sk,Gk);
    danger_map(N,sk1,Gk1);
    #define DANG(G,sc,a,b) ((G)[(a)*(sc)+(b)].c>=30 && (double)(G)[(a)*(sc)+(b)].s/(G)[(a)*(sc)+(b)].c < LOG2_3)

    /* count dangerous cells at each scale */
    int64_t Dk=0,Dk1=0;
    for(int a=0;a<sk;a++)for(int b=0;b<sk;b++)if(DANG(Gk,sk,a,b))Dk++;
    for(int a=0;a<sk1;a++)for(int b=0;b<sk1;b++)if(DANG(Gk1,sk1,a,b))Dk1++;
    printf("  dangerous cells: scale 3^%d -> %lld;  scale 3^%d -> %lld  (ratio %.3f)\n",
        k,(long long)Dk,k+1,(long long)Dk1,Dk?(double)Dk1/Dk:0);

    /* lift tree: for each dangerous cell at scale k, count dangerous lifts at k+1 */
    int64_t lifts_total=0,maxl=0;int hist[10]={0};int64_t ndang_occ=0;
    for(int a=0;a<sk;a++)for(int b=0;b<sk;b++){
        if(!DANG(Gk,sk,a,b))continue;ndang_occ++;
        int l=0;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){int a1=a+i*sk,b1=b+j*sk;if(DANG(Gk1,sk1,a1,b1))l++;}
        lifts_total+=l;if(l>maxl)maxl=l;hist[l]++;
    }
    double meanl=ndang_occ?(double)lifts_total/ndang_occ:0;
    printf("  LIFT TREE (k=%d -> %d): mean dangerous lifts/cell = %.4f, max = %lld\n",k,k+1,meanl,(long long)maxl);
    printf("    lift count histogram l=0..9: ");for(int i=0;i<=9;i++)printf("%d ",hist[i]);printf("\n");
    printf("    => %s (mean lift %s 1): dangerous set %s under refinement\n",
        meanl<1?"SUBCRITICAL":"not subcritical", meanl<1?"<":">=", meanl<1?"DILUTES":"persists/grows");

    free(Gk);free(Gk1);

    /* ---- survivor entropy via residue enumeration mod 2^M ---- */
    int M=28;int64_t Nodd=1LL<<(M-1);
    printf("\n--- survivor entropy (enumerate odd x<2^%d) ---\n",M);
    int MM=20;                                   /* track survival to m=MM odd steps */
    int64_t *soft=calloc(MM+1,8),*hard=calloc(MM+1,8);
    int nth=omp_get_max_threads();
    int64_t**st=malloc(nth*sizeof(int64_t*)),**ht=malloc(nth*sizeof(int64_t*));
    for(int t=0;t<nth;t++){st[t]=calloc(MM+1,8);ht[t]=calloc(MM+1,8);}
    #pragma omp parallel
    {int tid=omp_get_thread_num();int64_t*ls=st[tid],*lh=ht[tid];
     #pragma omp for schedule(static)
     for(uint64_t x0=1;x0<(1ULL<<M);x0+=2){uint64_t x=x0;int cum=0,D=0,m=0,softalive=1,hardalive=1;
        while(m<MM){uint64_t t=3*x+1;int b=__builtin_ctzll(t);if(cum+b+1>M)break;
            cum+=b;D+=b;m++;x=t>>b;
            if(softalive){if((double)D<=m*LOG2_3)ls[m]++;else softalive=0;}
            if(hardalive){if(b==1)lh[m]++;else hardalive=0;}}}}
    for(int t=0;t<nth;t++){for(int i=0;i<=MM;i++){soft[i]+=st[t][i];hard[i]+=ht[t][i];}free(st[t]);free(ht[t]);}
    free(st);free(ht);
    printf("  m  #soft-surv  frac      ratio    #hard-surv  frac(=2^-m?)\n");
    for(int m=1;m<=MM;m++){
        double rs=soft[m-1]>0?(double)soft[m]/soft[m-1]:0;
        printf("  %2d  %10lld  %.3e  %.4f   %10lld  %.3e\n",m,(long long)soft[m],(double)soft[m]/Nodd,rs,
            (long long)hard[m],(double)hard[m]/Nodd);
    }
    /* fit soft survival ratio (geometric region) */
    double lam=0;int c=0;for(int m=4;m<=12;m++)if(soft[m-1]>0){lam+=(double)soft[m]/soft[m-1];c++;}
    if(c)lam/=c;
    printf("  soft-danger survival lambda ~ %.4f (entropy gap vs full shift; e^{-I}=%.4f from Cramer I=0.055)\n",
        lam,exp(-0.0548));
    printf("  hard-danger survival = 1/2 exactly (Hensel)\n");
    free(soft);free(hard);
    return 0;
}
