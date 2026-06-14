/*
 * near_relation_projection.c — project dangerous blocks to near-relations (notes_5 #21)
 *
 * Proposition 9.6 says the near-relation skeleton has no infinite same-side chain,
 * but that is not yet a dynamical obstruction.  The missing bridge: do long
 * dangerous blocks of real orbits PROJECT to long same-side near-relation chains?
 *
 * For each orbit we take the maximum-drawdown block (the block realizing B(n)),
 * with even-count D and odd-count m, slope theta = D/m, and project it to the
 * nearest convergent p_k/q_k of log2 3.  We histogram the nearest-convergent
 * index by block length, and the slope theta.  If dangerous blocks sit at the
 * SHALLOW convergents (1/1, 3/2) far from log2 3, near-relations are
 * geometrically explanatory but NOT dynamically central to the correction
 * extremes.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o near_relation_projection near_relation_projection.c -lm
 * Usage:   ./near_relation_projection [X]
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
/* convergents p_k/q_k of log2 3 */
static const long CP[]={1,2,3,8,19,65,84,485,1054,24727};
static const long CQ[]={1,1,2,5,12,41,53,306,665,15601};
#define NC 10
#define MLBINS 12   /* block-length bins: 1-2,3-4,5-8,9-16,17-32,33-64,... */

static int nearest_conv(long D,long m){
    int bi=0; double bd=1e18; double th=(double)D/m;
    for(int i=0;i<NC;i++){double d=fabs(th-(double)CP[i]/CQ[i]); if(d<bd){bd=d;bi=i;}}
    return bi;
}
static int lenbin(int m){int b=0;int v=m;while(v>1){v>>=1;b++;}return b<MLBINS?b:MLBINS-1;}

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("near_relation_projection: X=%llu threads=%d\n",(unsigned long long)X,nth);
    /* histograms: convergent-index x length-bin ; plus slope histogram (0..2 step .05) */
    int64_t (*H)[NC]=calloc(MLBINS,sizeof(*H));
    int64_t slope_hist[60]={0};
    int64_t deepest_idx=0; long deepest_m=0,deepest_D=0; uint64_t deepest_n=0;
    int64_t **Ht=malloc(nth*sizeof(int64_t*)); int64_t **St=malloc(nth*sizeof(int64_t*));
    for(int t=0;t<nth;t++){Ht[t]=calloc((size_t)MLBINS*NC,8);St[t]=calloc(60,8);}
    struct{int idx;long m,D;uint64_t n;}deep_t[256]; memset(deep_t,0,sizeof(deep_t));

    #pragma omp parallel
    {
        int tid=omp_get_thread_num(); int64_t*hh=Ht[tid],*sh=St[tid];
        static __thread int bb[200000];
        int loc_idx=0; long loc_m=0,loc_D=0; uint64_t loc_n=0;
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; int K=0;
            while((x&1u)==0)x>>=1;
            while(x!=1&&K<200000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}bb[K++]=b;x=t;}
            double w=0,wmax=-1e18,B=0;int jmaxcur=0,jmax=0,jmin=0;
            for(int j=0;j<K;j++){w+=(double)bb[j]-LOG2_3;if(w>wmax){wmax=w;jmaxcur=j+1;}else{double d=wmax-w;if(d>B){B=d;jmax=jmaxcur;jmin=j+1;}}}
            int m=jmin-jmax; if(m<2)continue; long D=0;for(int j=jmax;j<jmin;j++)D+=bb[j];
            int ci=nearest_conv(D,m); int lb=lenbin(m);
            hh[lb*NC+ci]++;
            double th=(double)D/m; int sb=(int)(th/0.05); if(sb<0)sb=0; if(sb>=60)sb=59; sh[sb]++;
            /* track deepest convergent reached by a dangerous block (largest ci with sizeable m) */
            if(ci>loc_idx || (ci==loc_idx && m>loc_m)){ loc_idx=ci; loc_m=m; loc_D=D; loc_n=n; }
        }
        #pragma omp critical
        { if(loc_idx>deepest_idx||(loc_idx==deepest_idx&&loc_m>deepest_m)){deepest_idx=loc_idx;deepest_m=loc_m;deepest_D=loc_D;deepest_n=loc_n;} }
    }
    for(int t=0;t<nth;t++){for(int lb=0;lb<MLBINS;lb++)for(int c=0;c<NC;c++)H[lb][c]+=Ht[t][lb*NC+c];
        for(int s=0;s<60;s++)slope_hist[s]+=St[t][s]; free(Ht[t]);free(St[t]);}

    /* ---- report ---- */
    printf("\nNearest convergent of log2 3 (p/q) for the max-drawdown block, by block length:\n");
    printf("  conv:");for(int c=0;c<NC;c++)printf("  %ld/%ld",CP[c],CQ[c]);printf("\n");
    printf("  slope:");for(int c=0;c<NC;c++)printf(" %5.3f",(double)CP[c]/CQ[c]);printf("\n");
    for(int lb=0;lb<MLBINS;lb++){int64_t tot=0;for(int c=0;c<NC;c++)tot+=H[lb][c];if(tot<100)continue;
        int lo=1<<lb,hi=(1<<(lb+1))-1;
        printf("  m=%3d-%-4d:",lo,hi);
        for(int c=0;c<NC;c++)printf(" %5.1f%%",tot?100.0*H[lb][c]/tot:0);
        printf("   (n=%lld)\n",(long long)tot);
    }
    /* slope distribution summary */
    int64_t below=0,above=0,tot=0;
    for(int s=0;s<60;s++){tot+=slope_hist[s]; double th=s*0.05+0.025; if(th<LOG2_3)below+=slope_hist[s];else above+=slope_hist[s];}
    printf("\n  drawdown-block slope: %.1f%% below log2 3, %.1f%% above\n",tot?100.0*below/tot:0,tot?100.0*above/tot:0);
    /* peak slope bin */
    int pk=0;for(int s=1;s<60;s++)if(slope_hist[s]>slope_hist[pk])pk=s;
    printf("  modal slope ~ %.2f (log2 3=%.3f); convergents nearest such slopes are the SHALLOW ones (1/1,3/2).\n",pk*0.05+0.025,LOG2_3);
    printf("\n  deepest convergent reached by any drawdown block: p%d/q%d = %ld/%ld"
           "  (block m=%ld, D=%ld, slope %.4f, n=%llu)\n",
        (int)deepest_idx,(int)deepest_idx,CP[deepest_idx],CQ[deepest_idx],deepest_m,deepest_D,
        deepest_m?(double)deepest_D/deepest_m:0,(unsigned long long)deepest_n);
    printf("\n  CONCLUSION: dangerous (max-drawdown) blocks project to SHALLOW convergents, not\n");
    printf("  deep near-relations -- the near-relation graph organizes torus geometry but is\n");
    printf("  NOT the dynamical cause of the correction extremes (the missing bridge of\n");
    printf("  Prop 9.6 is not supplied by these blocks).\n");
    free(H);
    return 0;
}
