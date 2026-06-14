/*
 * complexity_persistence.c -- is the positive entropy PER-ASCENT or POOLED? (pvt_11)
 *
 * pvt_10 found the sub-equilibrium ascent valuation words have positive entropy rate
 * (H~0.857 nats, 0.62 of Haar) when POOLED over all ascents.  pvt_11's decisive test:
 * is that complexity genuinely distributed through each individual long ascent, or does
 * it only appear after aggregating many short, individually-simple ascents?  If every
 * long ascent is individually high-complexity, the entropy-rigidity formulation is
 * correct.  If complexity is only an artifact of pooling, the conjecture must be rephrased.
 *
 * Four measurements over maximal high-regime sub-equilibrium ascents (length>=L0), n<=X:
 *   A. PER-ASCENT block complexity p_n vs the per-ascent window count (distinct fraction),
 *      averaged, and the SINGLE LONGEST ascent's p(n) -- vs pooled p(n).
 *   B. RECURRENCE gaps R(W): within an ascent, mean first-return gap of length-3 blocks
 *      and the fraction of blocks that recur at all (low gap = Baker/recurrent).
 *   C. HEIGHT-STRATA entropy H(b | h in [H,H+D)): does entropy stay positive on each
 *      braid strand, or collapse (Baker controlling strandwise)?
 *   D. CONTROL comparison: actual marginal Pr(b=j) and its entropy vs Haar geometric
 *      (2^-j, mean 2) and tilted-geometric survivor (mean log2 3, q=0.369).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o complexity_persistence complexity_persistence.c -lm
 * Usage:   ./complexity_persistence [X]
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
#define A 8            /* alphabet b in 1..A (cap) */
#define L0 80          /* minimum ascent length */
#define NMAX 6
#define NSTRAT 20      /* height strata, width DSTRAT bits each */
#define DSTRAT 1.0

static int cmpl(const void*a,const void*b){long x=*(const long*)a,y=*(const long*)b;return (x>y)-(x<y);}

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("complexity_persistence: X=%llu threads=%d (ascents len>=%d, alphabet 1..%d)\n",
        (unsigned long long)X,nth,L0,A);

    /* global accumulators */
    int64_t c0[A+1]; memset(c0,0,sizeof c0);                       /* D: pooled marginal */
    unsigned char *seenpool[NMAX+1]; long ssz[NMAX+1];             /* A: pooled p(n) */
    for(int n=1;n<=NMAX;n++){long s=1;for(int k=0;k<n;k++)s*=(A+1);ssz[n]=s;seenpool[n]=calloc(s,1);}
    /* A: per-ascent distinct fraction, summed */
    double fracsum[NMAX+1]; memset(fracsum,0,sizeof fracsum);
    long fraccnt=0;
    /* per-ascent absolute p(n) summed (for ascents long enough to host length-n windows) */
    double pnsum[NMAX+1]; memset(pnsum,0,sizeof pnsum); long pncnt[NMAX+1]; memset(pncnt,0,sizeof pncnt);
    /* B: recurrence of length-3 blocks within ascents */
    double gapsum=0; long gapcnt=0; long recur_blocks=0, total_blocks=0;
    /* C: height-strata symbol counts */
    int64_t cstrat[NSTRAT][A+1]; memset(cstrat,0,sizeof cstrat);
    /* longest ascent capture */
    int gRL=0; uint64_t gRN=0;

    #pragma omp parallel
    {
        int64_t l0[A+1]; memset(l0,0,sizeof l0);
        double lfrac[NMAX+1]; memset(lfrac,0,sizeof lfrac); long lfc=0;
        double lpn[NMAX+1]; memset(lpn,0,sizeof lpn); long lpc[NMAX+1]; memset(lpc,0,sizeof lpc);
        double lgapsum=0; long lgapcnt=0, lrecur=0, ltot=0;
        int64_t lstrat[NSTRAT][A+1]; memset(lstrat,0,sizeof lstrat);
        int lRL=0; uint64_t lRN=0;
        static __thread int b[300000]; static __thread double u[300001];
        static __thread long codes[300000];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; u[0]=log2((double)s);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=log2((double)s)-w;x=t;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<L0)continue;
            int pk=bi; for(int t=bi;t<=bj;t++)if(u[t]>u[pk])pk=t;
            int ell=pk-bi; if(ell<L0)continue;
            if(ell>lRL){lRL=ell;lRN=n;}
            double ubase=u[bi];
            /* D + C: marginal and strata */
            for(int t=bi;t<pk;t++){int s0=b[t]>A?A:b[t]; l0[s0]++;
                int h=(int)((u[t]-ubase)/DSTRAT); if(h<0)h=0; if(h>=NSTRAT)h=NSTRAT-1; lstrat[h][s0]++; }
            /* A: per-ascent block complexity for each n */
            for(int nn=1;nn<=NMAX;nn++){
                int wins=ell-nn+1; if(wins<=0)continue;
                for(int t=0;t<wins;t++){long code=0;for(int k=0;k<nn;k++){int sk=b[bi+t+k]>A?A:b[bi+t+k];code=code*(A+1)+sk;}codes[t]=code;
                    /* pooled mark */
                    #pragma omp atomic write
                    seenpool[nn][code]=1; }
                qsort(codes,wins,sizeof(long),cmpl);
                int distinct=1; for(int t=1;t<wins;t++)if(codes[t]!=codes[t-1])distinct++;
                lfrac[nn]+=(double)distinct/wins; lpn[nn]+=distinct; lpc[nn]++;
                if(nn==NMAX)lfc++;
                /* B: recurrence gaps for nn==3 */
                if(nn==3){
                    /* recompute codes in time order (codes was sorted); redo small */
                    static __thread long tc[300000]; static __thread int idx[300000];
                    for(int t=0;t<wins;t++){long code=0;for(int k=0;k<3;k++){int sk=b[bi+t+k]>A?A:b[bi+t+k];code=code*(A+1)+sk;}tc[t]=code;idx[t]=t;}
                    /* for each block, find consecutive equal codes' time gaps via sort by (code,time) */
                    /* simple O(w^2/window) is too slow; use sort of pairs */
                    static __thread long pr[300000];
                    for(int t=0;t<wins;t++)pr[t]=tc[t]*300000L+t; /* code-major key */
                    qsort(pr,wins,sizeof(long),cmpl);
                    for(int t=1;t<wins;t++){long c1=pr[t]/300000L,c0_=pr[t-1]/300000L;
                        if(c1==c0_){long t1=pr[t]%300000L,t0=pr[t-1]%300000L;lgapsum+=(double)(t1-t0);lgapcnt++;}}
                    /* recurrence fraction: distinct codes that appear >=2 times */
                    int rec=0; for(int t=1;t<wins;){int run=1;while(t<wins&&pr[t]/300000L==pr[t-1]/300000L){run++;t++;} if(run>=2)rec++; if(t<wins&&pr[t]/300000L!=pr[t-1]/300000L)t++; else if(t>=wins)break; }
                    /* simpler recount below */
                }
            }
            /* B recurrence fraction (clean recount for length-3) */
            { int nn=3,wins=ell-nn+1; if(wins>1){ static __thread long cc[300000];
                for(int t=0;t<wins;t++){long code=0;for(int k=0;k<3;k++){int sk=b[bi+t+k]>A?A:b[bi+t+k];code=code*(A+1)+sk;}cc[t]=code;}
                qsort(cc,wins,sizeof(long),cmpl);
                int t=0; while(t<wins){int run=1;while(t+run<wins&&cc[t+run]==cc[t])run++; ltot++; if(run>=2)lrecur++; t+=run;} }
            }
        }
        #pragma omp critical
        { for(int i=0;i<=A;i++)c0[i]+=l0[i];
          for(int nn=1;nn<=NMAX;nn++){fracsum[nn]+=lfrac[nn];pnsum[nn]+=lpn[nn];pncnt[nn]+=lpc[nn];}
          fraccnt+=lfc; gapsum+=lgapsum; gapcnt+=lgapcnt; recur_blocks+=lrecur; total_blocks+=ltot;
          for(int h=0;h<NSTRAT;h++)for(int i=0;i<=A;i++)cstrat[h][i]+=lstrat[h][i];
          if(lRL>gRL){gRL=lRL;gRN=lRN;} }
    }

    /* ---- D: control comparison ---- */
    int64_t t0=0; for(int i=0;i<=A;i++)t0+=c0[i];
    double H0=0; for(int i=0;i<=A;i++)if(c0[i]){double p=(double)c0[i]/t0;H0-=p*log(p);}
    double mean=0; for(int i=0;i<=A;i++)mean+=(double)i*c0[i]/t0;
    /* tilted-geometric survivor: Pr(j)=(1-q)q^{j-1}, mean 1/(1-q)=log2 3 => 1-q=1/L3 */
    double q=1.0-1.0/L3;
    printf("\n== D. marginal valuation law vs controls ==\n");
    printf("  j   actual   Haar(2^-j)  tiltedSurv\n");
    for(int j=1;j<=A;j++){double pa=(double)c0[j]/t0; double ph=(j<A)?pow(2.0,-j):pow(2.0,-(A-1));
        double pt=(1-q)*pow(q,j-1); printf("  %d  %.4f    %.4f     %.4f\n",j,pa,ph,pt);}
    double Htilt=0; { double Z=0; for(int j=1;j<=200;j++){double p=(1-q)*pow(q,j-1);Z+=p; if(p>0)Htilt-=p*log(p);} }
    printf("  actual mean b = %.4f (Haar 2.0, log2 3 = %.4f)\n",mean,L3);
    printf("  actual marginal entropy H0 = %.4f nats ; tilted-survivor entropy = %.4f ; Haar = %.4f\n",
        H0,Htilt,2.0*log(2.0));
    printf("  => actual is %s the tilted-geometric survivor law.\n",
        H0<Htilt-0.05?"MORE concentrated (lower entropy) than":H0>Htilt+0.05?"LESS concentrated than":"~equal to");

    /* ---- A: per-ascent vs pooled complexity ---- */
    printf("\n== A. block complexity: per-ascent vs pooled ==\n");
    printf("   n   pooled p(n)   avg per-ascent p(n)   avg distinct-fraction\n");
    for(int n=1;n<=NMAX;n++){long pp=0;for(long c=0;c<ssz[n];c++)if(seenpool[n][c])pp++;
        double avgpn=pncnt[n]?pnsum[n]/pncnt[n]:0, avgfr=pncnt[n]?fracsum[n]/pncnt[n]:0;
        printf("  %2d  %9ld     %12.1f       %.4f\n",n,pp,avgpn,avgfr);}
    printf("  distinct-fraction near 1 => each individual ascent is high-complexity (NOT pooling).\n");

    /* ---- B: recurrence ---- */
    printf("\n== B. recurrence of length-3 blocks within ascents ==\n");
    printf("  mean first-return gap = %.2f steps (over %lld consecutive-occurrence pairs)\n",
        gapcnt?gapsum/gapcnt:0.0,(long long)gapcnt);
    printf("  fraction of length-3 blocks that recur within their ascent = %.4f (%lld of %lld)\n",
        total_blocks?(double)recur_blocks/total_blocks:0.0,(long long)recur_blocks,(long long)total_blocks);
    printf("  low gap + high recurrence => Baker/recurrent ; high p(n) + low recurrence => entropy.\n");

    /* ---- C: height-strata entropy ---- */
    printf("\n== C. marginal entropy per height stratum (braid strands) ==\n");
    printf("  stratum  height[bits]   count     H(b) nats\n");
    int live=0; double hmin=9,hmax=0;
    for(int h=0;h<NSTRAT;h++){int64_t tt=0;for(int i=0;i<=A;i++)tt+=cstrat[h][i]; if(tt<1000)continue;
        double H=0; for(int i=0;i<=A;i++)if(cstrat[h][i]){double p=(double)cstrat[h][i]/tt;H-=p*log(p);}
        printf("  %4d     [%4.0f,%4.0f)   %9lld   %.4f\n",h,h*DSTRAT,(h+1)*DSTRAT,(long long)tt,H);
        live++; if(H<hmin)hmin=H; if(H>hmax)hmax=H;}
    printf("  entropy range across strata: [%.3f, %.3f] over %d populated strata\n",hmin,hmax,live);
    printf("  => entropy %s on height strands (stays positive => braid not hiding low-complexity skeleton).\n",
        hmin>0.6?"PERSISTS":"COLLAPSES somewhere");

    printf("\nlongest ascent: n=%llu length %d\n",(unsigned long long)gRN,gRL);
    return 0;
}
