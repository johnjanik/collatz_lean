/*
 * endpoint_census.c — endpoint-ratio census on sub-equilibrium tails (pvt_5 #1,#2)
 *
 * On a sub-equilibrium tail (D_m - m log2 3 bounded above), the linear form
 *   Lambda_{i,j} = D_{i,j} log2 - (j-i) log3 - log(x_j/x_i)  = -log(1+A/(3^{j-i}x_i))
 * is automatically tiny.  Baker bites only on ENDPOINT-COMPARABLE subblocks
 * x_j/x_i in [2^-B, 2^B], where it becomes the near-relation
 *   N_{i,j} = | D_{i,j} - (j-i) log2 3 |   (i.e. 2^{D_{i,j}} ~ 3^{j-i}).
 *
 * Two questions:
 *  (Case I vs II) Are the longest sub-equilibrium tails HOVERING (value range
 *     bounded => many endpoint-comparable pairs => Baker-relevant) or GROWING
 *     (height-monotone => no comparable pairs => pure equidistribution)?
 *  (#2) For the comparable pairs, is N_{i,j} organized by the convergents of
 *     log2 3 (Baker/Diophantine), and how does the minimal N scale?
 *
 * Compile: gcc -O3 -march=native -fopenmp -o endpoint_census endpoint_census.c -lm
 * Usage:   ./endpoint_census [X]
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
/* convergents q of log2 3 (odd-step denominators) */
static const long CQ[]={1,1,2,5,12,41,53,306,665,15601};
static const long CP[]={1,2,3,8,19,65,84,485,1054,24727};
#define NC 10

/* longest sub-equilibrium high-regime tail of seed's orbit; returns length, sets *si,*ei */
static int longest_tail(uint64_t n,int*pi,int*pj){
    static __thread int b[300000]; static __thread float u[300001];
    unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; u[0]=(float)log2((double)s);
    while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=(float)(log2((double)s)-w);x=t;K++;}
    int best=0,bi=0,bj=0;
    for(int i=0;i<K;i++){ if(u[i]<UF)continue; int j=i+1; while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++; if(j-i>best){best=j-i;bi=i;bj=j;} }
    *pi=bi;*pj=bj; return best;
}

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    int nth=omp_get_max_threads();
    printf("endpoint_census: X=%llu threads=%d (floor 2^%.0f, C=%.1f)\n",(unsigned long long)X,nth,UF,CC);
    /* pass 1: find record tail + aggregate hovering/growing classification */
    int *rl=calloc(nth,sizeof(int)); uint64_t *rn=calloc(nth,sizeof(uint64_t));
    int64_t hov=0,grow=0;
    #pragma omp parallel reduction(+:hov,grow)
    {
        int tid=omp_get_thread_num();
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            int i,j; int L=longest_tail(n,&i,&j);
            if(L<40)continue;
            /* classify by value range over the tail (re-extract u) */
            static __thread int b[300000]; static __thread float u[300001];
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; u[0]=(float)log2((double)s);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=(float)(log2((double)s)-w);x=t;K++;}
            double umin=1e18,umax=-1e18; for(int t=i;t<=j;t++){if(u[t]<umin)umin=u[t];if(u[t]>umax)umax=u[t];}
            if(umax-umin < 4.0) hov++; else grow++;     /* hovering: <16x value range over tail */
            if(L>rl[tid]){rl[tid]=L;rn[tid]=n;}
        }
    }
    int RL=0; uint64_t RN=0; for(int t=0;t<nth;t++) if(rl[t]>RL){RL=rl[t];RN=rn[t];}
    printf("\nCase I vs II (tails with L>=40):  hovering(range<4)=%lld  growing=%lld  (hov frac %.3f)\n",
        (long long)hov,(long long)grow, (double)hov/(hov+grow+1e-9));
    printf("record tail: n=%llu  length=%d\n",(unsigned long long)RN,RL);

    /* pass 2: detailed endpoint census on the record tail */
    int i0,j0; longest_tail(RN,&i0,&j0);
    static int bb2[300000]; static double uu[300001]; static int Dd[300001];
    { unsigned __int128 x=RN; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; uu[0]=log2((double)s); Dd[0]=0;
      while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}bb2[K]=b;w+=(double)b-L3;uu[K+1]=log2((double)s)-w;Dd[K+1]=Dd[K]+b;x=t;K++;} }
    int len=j0-i0;
    double dmin=1e18,dmax=-1e18; for(int t=i0;t<=j0;t++){double d=uu[t]-uu[i0];if(d<dmin)dmin=d;if(d>dmax)dmax=d;}
    printf("  tail value range: delta in [%.2f, %.2f] (%.1fx) => %s\n",dmin,dmax,exp2(dmax-dmin),
        (dmax-dmin<4.0)?"HOVERING (Case I)":"GROWING (Case II)");
    /* endpoint-comparable pairs with |u_j-u_i| <= B; near-relation N=|D_{i,j}-(j-i)L3| */
    double B=1.0; int npair=0; double minN=1e18; int argq=0,argL=0;
    int64_t convhist[NC]={0};
    for(int a=i0;a<j0;a++)for(int bb=a+1;bb<=j0;bb++){
        if(fabs(uu[bb]-uu[a])>B)continue; npair++;
        int dq=bb-a; long dD=Dd[bb]-Dd[a];
        double N=fabs((double)dD-(double)dq*L3);
        if(N<minN){minN=N;argq=dq;argL=(int)dD;}
        /* nearest convergent by denominator dq */
        int bestc=0; double bd=1e18; for(int c=0;c<NC;c++){double dd=fabs((double)dq/CQ[c]-1.0)+fabs((double)dD/CP[c]-1.0); if(dd<bd){bd=dd;bestc=c;}}
        if(fabs((double)dD/dq-L3)<0.02) convhist[bestc]++;   /* near-equilibrium subblock */
    }
    printf("  endpoint-comparable pairs (|log2 x_j/x_i|<=%.0f): %d of %d total\n",B,npair,len*(len+1)/2);
    printf("  minimal near-relation N=|D_{i,j}-(j-i)log2 3| = %.5f  at (q=%d, p=%d, slope=%.4f)\n",
        minN,argq,argL, argq?(double)argL/argq:0);
    printf("  near-equilibrium subblock slopes by nearest convergent p/q of log2 3:\n   ");
    for(int c=0;c<NC;c++) if(convhist[c])printf(" %ld/%ld:%lld",CP[c],CQ[c],(long long)convhist[c]);
    printf("\n  (clustering at convergents => Case-I tails are Baker-governed; minimal N vs Baker bound\n");
    printf("   C/q^kappa is the obstruction to long hovering sub-equilibrium tails.)\n");
    free(rl);free(rn);
    return 0;
}
