/*
 * residue_extinction.c -- explicit residue formula + fixed-integer extinction (pvt_18)
 *
 * pvt_18: the obstruction is purely arithmetic realization (residue stabilization), not
 * word statistics.  Two deliverables:
 *
 * PART A (route 1): verify the explicit canonical-residue / lift formula
 *     r_m == 3^{-m} (2^{D_m} - A_m)  (mod 2^{D_m+1}),     A_{m+1}=3A_m+2^{D_m}, A_0=0.
 * (Derivation: x realizes w_m iff v2(3^j x + A_j)=D_j for all j; the step-m constraint is
 *  3^m x + A_m == 2^{D_m} mod 2^{D_m+1}.  Equivalently r_m=x_0 reduces to x_m being odd.)
 * The lift digit k_m = (r_{m+1}-r_m)/2^{D_m+1} mod 2^{b_m}; for a FIXED integer x_0,
 * r_m=x_0, so k_m=0 once 2^{D_m+1}>x_0 -- stabilization is just "x_0 is finite."
 *
 * PART B (route 5): fixed-integer extinction.  For x_0<=X, the confinement (sub-eq high-
 * regime) tree above x_0 is the single orbit; measure the extinction depth T(x_0)=longest
 * confined run, its growth with X and with log2(x_0), and TEST pvt_18's sub-question:
 * are the DEEPEST-confinement orbits enriched in near-equilibrium (Baker/convergent)
 * blocks, or are they entropically generic like typical confined orbits?
 *
 * Compile: gcc -O3 -march=native -fopenmp -o residue_extinction residue_extinction.c -lm
 * Usage:   ./residue_extinction [X]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned __int128 u128;
static const double L3=1.5849625007211561815;
#define UF 12.0
#define CC 2.0

/* modular inverse of a (odd) mod 2^k via Newton */
static u128 inv2(u128 a,int k){ u128 x=1; for(int i=0;i<7;i++) x=x*(2-a*x); if(k<128) x&=(((u128)1<<k)-1); return x; }

/* PART A: verify r_m == 3^{-m}(2^{D_m}-A_m) mod 2^{D_m+1} for one x0, up to D+1<=120 */
static void verify(uint64_t x0){
    u128 x=x0; int D=0,m=0; u128 A=0; u128 pow3=1; int ok=1,checks=0;
    while(m<200){
        int K=D+1; if(K>=120)break;
        u128 mod=((u128)1<<(D+1));
        /* r_pred = 3^{-m}(2^{D}-A) mod 2^{D+1} */
        u128 inv=inv2(pow3,D+1);
        u128 rp=( ( ( ((u128)1<<D) - (A&(mod-1)) ) % mod + mod ) % mod * inv ) % mod;
        u128 xr=x0 & (mod-1);
        if(rp!=xr){ok=0;}
        checks++;
        /* advance one accelerated step */
        u128 t=3*x+1; int b=0; while((t&1)==0){t>>=1;b++;}
        A=3*A+((u128)1<<D);     /* A_{m+1}=3A_m+2^{D_m} */
        D+=b; pow3*=3; x=t; m++;
        if(x==1)break;
    }
    printf("  x0=%llu: %d residue checks, formula %s\n",(unsigned long long)x0,checks,ok?"VERIFIED":"FAILED");
}

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("residue_extinction: X=%llu threads=%d\n",(unsigned long long)X,nth);

    printf("\n== Part A: explicit residue formula r_m = 3^{-m}(2^{D_m}-A_m) mod 2^{D_m+1} ==\n");
    verify(27); verify(703); verify(279070689ULL); verify(123456789ULL);

    /* == Part B: extinction + Baker enrichment == */
    /* per-thread: record deepest orbits; accumulate depth histogram and near-eq block stats */
    #define TOPK 12
    int gdep[TOPK]; uint64_t gx0[TOPK]; double gbak[TOPK]; for(int i=0;i<TOPK;i++){gdep[i]=0;gx0[i]=0;gbak[i]=0;}
    long depthhist[300]; memset(depthhist,0,sizeof depthhist);
    double sampBak=0; long sampN=0;             /* near-eq block fraction over typical confined runs */
    double dep_vs_size_s=0,dep_vs_size_s2=0; long dvN=0; /* depth vs log2(x0) */

    #pragma omp parallel
    {
        int ldep[TOPK]; uint64_t lx0[TOPK]; double lbak[TOPK]; for(int i=0;i<TOPK;i++){ldep[i]=0;lx0[i]=0;lbak[i]=0;}
        long lhist[300]; memset(lhist,0,sizeof lhist);
        double lsB=0; long lsN=0; double ls=0,ls2=0; long ldv=0;
        static __thread int b[300000]; static __thread int Dp[300001]; static __thread double u[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n+=2){          /* odd starts */
            u128 x=n; int K=0; double w=0; u[0]=log2((double)n); Dp[0]=0;
            while(x!=1&&K<300000){u128 t=3*x+1;int bb=0;while((t&1)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=log2((double)n)-w;Dp[K+1]=Dp[K]+bb;x=t;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<40)continue;
            int pk=bi; for(int t=bi;t<=bj;t++)if(u[t]>u[pk])pk=t; int len=pk-bi;
            if(len<40)continue;
            if(len<300)lhist[len]++;
            /* near-eq (Baker/convergent hovering) block fraction: length-8 blocks with mean b near log2 3 */
            int near=0,tot=0; for(int t=bi;t+8<=pk;t++){ double dens=(double)(Dp[t+8]-Dp[t])/8.0; tot++; if(fabs(dens-L3)<0.12)near++; }
            double bakfrac= tot? (double)near/tot : 0;
            ls+=log2((double)n)>0?(double)len/log2((double)n):0; ls2+=0; ldv++; (void)ls2;
            /* sample for typical baseline (every orbit with len>=40) */
            lsB+=bakfrac; lsN++;
            /* maintain top-K deepest */
            if(len>ldep[TOPK-1]){ int p=TOPK-1; ldep[p]=len;lx0[p]=n;lbak[p]=bakfrac;
                while(p>0&&ldep[p]>ldep[p-1]){int td=ldep[p];ldep[p]=ldep[p-1];ldep[p-1]=td;uint64_t tx=lx0[p];lx0[p]=lx0[p-1];lx0[p-1]=tx;double tb=lbak[p];lbak[p]=lbak[p-1];lbak[p-1]=tb;p--;} }
        }
        #pragma omp critical
        {
            for(int i=0;i<300;i++)depthhist[i]+=lhist[i];
            sampBak+=lsB; sampN+=lsN; dep_vs_size_s+=ls; dvN+=ldv;
            /* merge top-K */
            for(int i=0;i<TOPK;i++){ if(ldep[i]>gdep[TOPK-1]){int p=TOPK-1;gdep[p]=ldep[i];gx0[p]=lx0[i];gbak[p]=lbak[i];
                while(p>0&&gdep[p]>gdep[p-1]){int td=gdep[p];gdep[p]=gdep[p-1];gdep[p-1]=td;uint64_t tx=gx0[p];gx0[p]=gx0[p-1];gx0[p-1]=tx;double tb=gbak[p];gbak[p]=gbak[p-1];gbak[p-1]=tb;p--;} } }
        }
    }

    printf("\n== Part B: fixed-integer extinction (every orbit's confined run is finite) ==\n");
    long totruns=0; for(int i=0;i<300;i++)totruns+=depthhist[i];
    printf("  confined runs (len>=40): %ld ; depth distribution tail:\n",totruns);
    for(int d=40;d<300;d+=20){ long c=0; for(int k=d;k<d+20&&k<300;k++)c+=depthhist[k]; if(c)printf("    depth %3d-%3d: %ld\n",d,d+19,c); }
    printf("  mean (confined-run length / log2 x0) = %.3f  (extinction depth vs integer size)\n", dvN?dep_vs_size_s/dvN:0);

    double typBak= sampN? sampBak/sampN : 0;
    printf("\n  Baker/near-equilibrium block fraction (length-8 blocks, |density-log2 3|<0.12):\n");
    printf("    typical confined run: %.4f\n",typBak);
    double dtopBak=0; for(int i=0;i<TOPK;i++)dtopBak+=gbak[i]; dtopBak/=TOPK;
    printf("    deepest %d orbits   : %.4f\n",TOPK,dtopBak);
    printf("\n  deepest-confinement orbits:\n    rank  x0           depth   near-eq frac\n");
    for(int i=0;i<TOPK;i++) printf("    %3d   %-11llu  %4d    %.4f\n",i+1,(unsigned long long)gx0[i],gdep[i],gbak[i]);
    printf("\n  Interpretation: if deepest near-eq frac ~ typical => deep confinement is ENTROPICALLY\n");
    printf("  GENERIC, not Baker/convergent-driven (consistent with pvt_10-17). Enrichment would mean\n");
    printf("  extinction proceeds via Baker structure (companion machinery).\n");
    return 0;
}
