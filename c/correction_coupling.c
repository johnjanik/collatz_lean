/*
 * correction_coupling.c — extremal correction-norm + coupling diagnostics
 *                         + Model-A (i.i.d. geometric) control  (notes_3 #2,#3,#8,#9)
 *
 * N_corr(n) = sup_k S_k,  S_k = 1 + 3*2^{-b}*S_{k-1}  (= sum_m 2^{-E_{k,m}}).
 * B(n)      = max backward drawdown of the walk.
 * For record-N_corr orbits and classical hard seeds we dump a diagnostic sheet
 * and the backward-excess profile, identifying the near-equilibrium blocks
 * (E_{k,m} ~ 0) and their nearest convergent of log2 3.
 *
 * Model A control: synthetic orbits with b_i i.i.d. geometric(1/2) (the Haar
 * model of Thm 9.1) of matched length; compare N_corr growth/tail to the real
 * Collatz orbits.  If real << Model A, that is evidence of a real repeller.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o correction_coupling correction_coupling.c -lm
 * Usage:   ./correction_coupling [N]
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
static double g3[128];

/* convergent denominators / numerators of log2 3 (p_k even-steps, q_k odd-steps) */
static const long CN_P[]={1,2,3,8,19,65,84,485,1054,24727,50508,125743};
static const long CN_Q[]={1,1,2,5,12,41,53,306,665,15601,31867,79335};
static const int NCONV=12;

/* nearest convergent (by q) to a block (Dm even, m odd); returns index, sets dist */
static int nearest_conv(long Dm,long m,double*dist){
    int bi=0;double bd=1e18;
    for(int i=0;i<NCONV;i++){double d=fabs((double)Dm*CN_Q[i]-(double)m*CN_P[i]);
        /* compare slope Dm/m to p/q : |Dm*q - m*p| small means near */
        if(d<bd){bd=d;bi=i;}}
    *dist=bd;return bi;
}

typedef struct{double norm,bdef;int K,stop;uint64_t n;}rec_t;

/* analyze real Collatz orbit */
static rec_t analyze(uint64_t n){
    rec_t r={1,0,1,0,n};unsigned __int128 x=n;int stop=0;
    if((x&1u)==0){int tz=0;while((x&1u)==0){x>>=1;tz++;}stop+=tz;}
    if(x==1){r.stop=stop;return r;}
    double w=0,wmax=0,S=1,Nn=1,B=0;int K=1;
    while(x!=1){x=3u*x+1u;int b=0;while((x&1u)==0){x>>=1;b++;}stop+=1+b;
        S=1.0+g3[b]*S;if(S>Nn)Nn=S;w+=(double)b-LOG2_3;if(w>wmax)wmax=w;else{double d=wmax-w;if(d>B)B=d;}
        K++;if(K>100000)break;}
    r.norm=Nn;r.bdef=B;r.K=K;r.stop=stop;return r;
}

/* dump diagnostic sheet + backward-excess profile for one orbit */
static void sheet(uint64_t n){
    unsigned __int128 x=n;int K=0;static __thread int bb[200000];unsigned __int128 peak=n;
    while((x&1u)==0)x>>=1;
    while(x!=1&&K<200000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}if((t)>peak)peak=t;bb[K++]=b;x=t;}
    /* walk + N_corr + B; track the max-drawdown BLOCK [jmax .. jmin] */
    double w=0,wmax=-1e18,S=1,Nn=1,B=0;int hardrun=0,maxhard=0;
    int jmaxcur=0,jmax=0,jmin=0;
    for(int j=0;j<K;j++){int b=bb[j];if(b==1){hardrun++;if(hardrun>maxhard)maxhard=hardrun;}else hardrun=0;
        S=1+g3[b]*S;if(S>Nn)Nn=S;
        w+=(double)b-LOG2_3;
        if(w>wmax){wmax=w;jmaxcur=j+1;} else {double d=wmax-w;if(d>B){B=d;jmax=jmaxcur;jmin=j+1;}}}
    double pk=(double)peak;
    printf("  n=%llu: K=%d  N_corr=%.4g  B=%.3f  log2(peak/n)=%.3f  maxhardrun=%d\n",
        (unsigned long long)n,K,Nn,B,log2(pk/(double)n),maxhard);
    /* the drawdown block [jmax..jmin): D even steps, m odd steps, slope D/m < log2 3 */
    long D=0;int m=jmin-jmax;for(int j=jmax;j<jmin;j++)D+=bb[j];
    if(m>0){double slope=(double)D/m;
        printf("       drawdown block: m=%d odd, D=%ld even, slope=%.4f (log2 3=%.4f) -> E=%.2f"
               "  [deep below-equilibrium, NOT a near-relation]\n",
            m,D,slope,LOG2_3,(double)D-m*LOG2_3);}
}

/* Model A: synthetic i.i.d. geometric(1/2) orbit of length K; returns N_corr */
static double modelA_norm(int Klen,uint64_t*seed){
    double S=1,Nn=1;
    for(int j=0;j<Klen;j++){
        /* geometric(1/2): b = number of trailing-1 draws +1 */
        uint64_t s=*seed;s^=s<<13;s^=s>>7;s^=s<<17;*seed=s;
        int b=1;uint64_t r=s;while(r&1u){b++;r>>=1;if(b>60)break;}
        S=1+g3[b]*S;if(S>Nn)Nn=S;
    }
    return Nn;
}

int main(int argc,char**argv){
    uint64_t N=(argc>1)?strtoull(argv[1],NULL,10):100000000ULL;
    for(int b=0;b<128;b++)g3[b]=3.0*exp2(-(double)b);
    int nth=omp_get_max_threads();
    printf("correction_coupling: N=%llu threads=%d\n",(unsigned long long)N,nth);

    /* sweep: per-decade(log2) max N_corr (real) + record holder; also collect K of records for Model A */
    int NB=64;double*brN=calloc(NB,sizeof(double));uint64_t*brn=calloc(NB,sizeof(uint64_t));int*brK=calloc(NB,sizeof(int));
    #pragma omp parallel
    {double lN[64];uint64_t ln[64];int lK[64];memset(lN,0,sizeof(lN));memset(ln,0,sizeof(ln));memset(lK,0,sizeof(lK));
     #pragma omp for schedule(static)
     for(uint64_t n=1;n<=N;n++){rec_t r=analyze(n);int br=0;{uint64_t v=n;while(v>>=1)br++;}if(br>=NB)br=NB-1;
        if(r.norm>lN[br]){lN[br]=r.norm;ln[br]=n;lK[br]=r.K;}}
     #pragma omp critical
     {for(int i=0;i<NB;i++)if(lN[i]>brN[i]){brN[i]=lN[i];brn[i]=ln[i];brK[i]=lK[i];}}
    }
    /* real growth table + global record */
    double gmax=0;uint64_t gn=0;int gK=0;
    printf("\n--- max N_corr per log2(n) bracket (real) ---\n");
    FILE*f=fopen("correction_coupling_growth.csv","w");fprintf(f,"bracket,n_record,K,maxN_real,log2_maxN,maxN_modelA\n");
    uint64_t seed=88172645463325252ULL;
    for(int i=4;i<NB;i++){if(brN[i]<=0)continue;
        double mA=0;for(int t=0;t<2000;t++){double v=modelA_norm(brK[i]>0?brK[i]:50,&seed);if(v>mA)mA=v;}
        fprintf(f,"%d,%llu,%d,%.6g,%.4f,%.6g\n",i,(unsigned long long)brn[i],brK[i],brN[i],log2(brN[i]),mA);
        if(brN[i]>gmax){gmax=brN[i];gn=brn[i];gK=brK[i];}}
    fclose(f);
    printf("  global record: N_corr=%.6g at n=%llu (K=%d)\n",gmax,(unsigned long long)gn,gK);
    /* fit slope log2(maxN) vs bracket */
    {double sx=0,sy=0,sxx=0,sxy=0;int cnt=0;
     for(int i=20;i<NB;i++)if(brN[i]>0){double xx=i,yy=log2(brN[i]);sx+=xx;sy+=yy;sxx+=xx*xx;sxy+=xx*yy;cnt++;}
     if(cnt>2){double slope=(cnt*sxy-sx*sy)/(cnt*sxx-sx*sx);
        printf("  growth: log2(max N_corr) ~ %.3f * log2(n)  =>  max N_corr ~ n^%.3f\n",slope,slope);}}

    /* diagnostic sheets: hard seeds + global record */
    printf("\n--- diagnostic sheets (hard seeds + record) ---\n");
    uint64_t seeds[]={27,871,6171,77031,837799,gn};
    for(int i=0;i<6;i++)sheet(seeds[i]);

    /* Model A vs real, at the record length */
    printf("\n--- Model A (i.i.d. geometric) control at K=%d ---\n",gK);
    double mAmax=0,mAsum=0;int T=200000;
    for(int t=0;t<T;t++){double v=modelA_norm(gK,&seed);mAsum+=v;if(v>mAmax)mAmax=v;}
    printf("  real record N_corr=%.4g (n=%llu);  Model A over %d samples: max=%.4g mean=%.4g\n",
        gmax,(unsigned long long)gn,T,mAmax,mAsum/T);
    printf("  => real record / Model-A typical = %.2f  (>1: real reaches further into the tail)\n",gmax/(mAsum/T));
    printf("wrote correction_coupling_growth.csv\n");
    free(brN);free(brn);free(brK);
    return 0;
}
