/*
 * exponent_polygon.c — S-unit correction-sum dominance & exponent polygon (pvt_9)
 *
 * The accelerated identity: 2^{D_m} x_m - 3^m x_0 = A_m = sum_{j<m} 3^{m-1-j} 2^{D_j}.
 * Each term T_j has log2 T_j = (m-1-j) log2 3 + D_j = (m-1) log2 3 - delta_j, where
 *   delta_j = j log2 3 - D_j = log2(x_j/x_0)  (the height above the start).
 * So A_m is dominated by the orbit's LOWEST points (smallest delta_j), and the
 * exponent points (D_j, j) form a polygon whose hull edges have slope = block
 * valuation density D_{i,j}/(j-i).  Tests of the S-unit Transference Conjecture:
 *   1. Is A_m dominated by few terms (near the minimum of delta) or many?
 *   2. Where do the dominant terms sit (early/middle/late)?
 *   3. Do the lower-hull edge slopes cluster at convergents of log2 3 (Baker strips)?
 *   5. Is the ascent monotone in delta, or does it dip (approximate cancellation)?
 *
 * Compile: gcc -O3 -march=native -fopenmp -o exponent_polygon exponent_polygon.c -lm
 * Usage:   ./exponent_polygon [X]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
static const double L3=1.5849625007211561815;
#define UF 12.0
#define CC 2.0
static const long CQ[]={1,1,2,5,12,41,53,306,665,15601};
static const long CP[]={1,2,3,8,19,65,84,485,1054,24727};
#define NC 10

static int longest_tail(uint64_t n,int*pi,int*pj,int*bb,double*uu,int*DD){
    unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; uu[0]=log2((double)s); DD[0]=0;
    while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}bb[K]=b;w+=(double)b-L3;uu[K+1]=log2((double)s)-w;DD[K+1]=DD[K]+b;x=t;K++;}
    int best=0,bi=0,bj=0;
    for(int i=0;i<K;i++){if(uu[i]<UF)continue;int j=i+1;while(j<=K&&uu[j]>=UF&&(uu[j]-uu[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
    *pi=bi;*pj=bj;return best;
}

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    int *rl=calloc(nth,sizeof(int)); uint64_t *rn=calloc(nth,sizeof(uint64_t));
    #pragma omp parallel
    { int tid=omp_get_thread_num(); static __thread int b[300000],D[300001]; static __thread double u[300001];
      #pragma omp for schedule(dynamic,200000)
      for(uint64_t n=1;n<=X;n++){int i,j;int L=longest_tail(n,&i,&j,b,u,D);if(L>rl[tid]){rl[tid]=L;rn[tid]=n;}} }
    int RL=0; uint64_t RN=0; for(int t=0;t<nth;t++)if(rl[t]>RL){RL=rl[t];RN=rn[t];}
    printf("exponent_polygon: record growing ascent n=%llu (tail length %d)\n",(unsigned long long)RN,RL);

    static int bb[300000],DD[300001]; static double uu[300001];
    int i0,j0; longest_tail(RN,&i0,&j0,bb,uu,DD);
    int pk=i0; for(int t=i0;t<=j0;t++)if(uu[t]>uu[pk])pk=t;
    int m=pk-i0;
    /* delta_j relative to the ascent start i0 (the relevant block) */
    static double delta[300001];
    double D0=DD[i0];
    for(int j=0;j<=m;j++) delta[j]=(double)j*L3 - (DD[i0+j]-D0);   /* = log2(x_{i0+j}/x_{i0}) */

    /* dominance: log2 T_j = (m-1)log2 3 - delta_j ; max at min delta */
    double dmin=1e18; int jmin=0; for(int j=0;j<m;j++){if(delta[j]<dmin){dmin=delta[j];jmin=j;}}
    int w1=0,w2=0,w4=0; for(int j=0;j<m;j++){double g=delta[j]-dmin; if(g<=1)w1++; if(g<=2)w2++; if(g<=4)w4++;}
    printf("\n#1,2 dominance of A_m (min delta=%.3f at j=%d of %d):\n",dmin,jmin,m);
    printf("   terms within 1 bit of dominant: %d ; within 2: %d ; within 4: %d (of %d)\n",w1,w2,w4,m);
    printf("   dominant region: %s third of the ascent\n", jmin< m/3?"EARLY":jmin<2*m/3?"MIDDLE":"LATE");
    printf("   => A_m dominated by the orbit's LOWEST points (few terms): %s\n",
        w1<=5?"FEW-TERM domination":"SPREAD across many terms");

    /* #5 monotone vs dipping: count strict descents of delta */
    int dips=0; for(int j=1;j<=m;j++) if(delta[j]<delta[j-1]-1e-9)dips++;
    printf("\n#5 delta path: %d descents over %d steps (ascent is %s)\n",dips,m,
        dips< m/4?"near-monotone (no cancellation)":"dipping (local cancellation)");

    /* #3 lower convex hull of (j, delta_j); edge slopes vs convergents of log2 3 */
    /* hull: indices forming lower envelope of delta vs j. slope of edge = d(delta)/dj = log2 3 - block density */
    static int hull[300001]; int hn=0;
    for(int j=0;j<=m;j++){
        while(hn>=2){ int a=hull[hn-2],b=hull[hn-1];
            double cr=(delta[b]-delta[a])*(j-a)-(delta[j]-delta[a])*(b-a);
            if(cr<=0)hn--; else break; }
        hull[hn++]=j;
    }
    printf("\n#3 lower convex hull of exponent path: %d edges. edge slopes = block valuation density\n",hn-1);
    printf("   (slope = D_{i,j}/(j-i) = log2 3 - d(delta)/dj). nearest convergent p/q of log2 3:\n   ");
    int64_t convhit=0,total=0;
    for(int e=0;e+1<hn;e++){ int a=hull[e],b=hull[e+1]; long dD=(DD[i0+b]-DD[i0+a]); int dj=b-a;
        double slope=(double)dD/dj; total++;
        int bc=0; double bd=1e18; for(int c=0;c<NC;c++){double dd=fabs(slope-(double)CP[c]/CQ[c]);if(dd<bd){bd=dd;bc=c;}}
        if(bd<0.03){convhit++; if(e<12)printf(" %ld/%ld",CP[bc],CQ[bc]);}
        else if(e<12)printf(" [%.2f]",slope);
    }
    printf("\n   hull edges near a convergent slope (|dev|<0.03): %lld of %lld\n",(long long)convhit,(long long)total);
    printf("   => the dominant (hull) staircase edges %s convergent slopes of log2 3:\n",
        (double)convhit/total>0.5?"CLUSTER at":"do NOT cluster at");
    printf("      this is the S-unit form of the Baker substructure; the rises between hull edges\n");
    printf("      are the height separation (braid). An infinite ascent => infinite hull staircase;\n");
    printf("      whether its convergent edges must compose (Baker) or stay height-separated is the\n");
    printf("      S-unit Transference Conjecture -- the same irreducible split, Diophantine view.\n");
    free(rl);free(rn);
    return 0;
}
