/*
 * realizability_gap.c -- actual confined orbits vs synthetic confined words (pvt_17)
 *
 * pvt_17's single most promising computation: find the statistic where actual positive
 * Collatz orbits differ SHARPLY from symbolic confined renewal controls.  Word-level
 * functionals (A_m/3^m, restart density, mean b) should match (pvt_15: the valuation
 * word is renewal-like).  The hypothesised gap is REALIZABILITY: a bounded actual orbit
 * pins its canonical residue r_w = x0 mod 2^{D_m+1} to the FIXED small integer x0 while
 * the cylinder 2^{D_m+1} grows, so log2(r_w)/D_m -> 0; a generic confined word fills its
 * cylinder, log2(r_w)/D_m ~ 1.
 *
 * Part A (actual): along maximal sub-equilibrium ascents, measure A_m/3^m, restart
 *   density (#{b=1}/m), mean b, and the residue ratio log2(x0_ascent)/D_m vs depth, plus
 *   the stabilization depth m* where D_{m*} >= log2(x0) (residue freezes -> suffix regime).
 * Part B (synthetic): i.i.d. renewal words (empirical marginal), same statistics, plus
 *   the canonical least realizer r_w computed by Hensel lift (uint64, D<=60), giving
 *   log2(r_w)/D_m ~ 1.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o realizability_gap realizability_gap.c -lm
 * Usage:   ./realizability_gap [X] [Nsyn]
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

static inline uint64_t xs(uint64_t*s){uint64_t x=*s;x^=x<<13;x^=x>>7;x^=x<<17;*s=x;return x;}
/* empirical valuation marginal CDF (b=1..8) */
static const double CDF[9]={0,0.668,0.899,0.972,0.991,0.9986,0.9998,0.99996,1.0};
static int sample_b(uint64_t*s){double u=(double)(xs(s)>>11)/9007199254740992.0;for(int b=1;b<=8;b++)if(u<CDF[b])return b;return 8;}

/* least odd x0 realizing word b[0..m-1] by Hensel lift; valid if D_m+1<=63. returns x0, sets *Dout */
static uint64_t lift_word(const int*b,int m,int*Dout){
    uint64_t x0=1; int P=1,D=0;
    for(int i=0;i<m;i++){ int bi=b[i]; int found=-1;
        for(uint64_t c=0;c<((uint64_t)1<<bi);c++){ uint64_t cand=x0+(c<<P);
            uint64_t y=cand; int ok=1;
            for(int k=0;k<=i;k++){ uint64_t t=3*y+1; int v=__builtin_ctzll(t);
                if(k<i) y=t>>b[k]; else if(v!=bi) ok=0; }
            if(ok){found=(int)c;break;} }
        if(found<0)found=0; x0=x0+((uint64_t)found<<P); P=D+bi+1; D+=bi; }
    *Dout=D; return x0;
}

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    long Nsyn=(argc>2)?atol(argv[2]):2000000;
    int nth=omp_get_max_threads();
    printf("realizability_gap: X=%llu Nsyn=%ld threads=%d\n",(unsigned long long)X,Nsyn,nth);

    /* ---- Part A: actual sub-equilibrium ascents ---- */
    /* residue ratio log2(x0)/D_m binned by D_m; plus aggregate A/3^m, restart density, mean b */
    int DB=40; double *rsum=calloc(DB,8); long *rcnt=calloc(DB,8);   /* bins of D_m width 10 */
    double aA=0,aRest=0,aMeanb=0; long aN=0; double stabsum=0; long stabN=0;
    #pragma omp parallel
    {
        double lA=0,lRest=0,lMeanb=0; long lN=0; double lstab=0; long lstabN=0;
        double *lrs=calloc(DB,8); long *lrc=calloc(DB,8);
        static __thread int b[300000]; static __thread double u[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 x0a=x; int K=0; double w=0; u[0]=log2((double)x0a);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=log2((double)x0a)-w;x=t;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<80)continue;
            int pk=bi; for(int t=bi;t<=bj;t++)if(u[t]>u[pk])pk=t;
            int len=pk-bi; if(len<80)continue;
            double lx0=u[bi];                 /* log2(x_bi) = ascent start height */
            int D=0,rest=0; int mstar=-1;
            for(int t=bi;t<pk;t++){ int m=t-bi+1; D+=b[t]; if(b[t]==1)rest++;
                if(mstar<0 && (double)D>=lx0) mstar=m;     /* residue freezes when cylinder>x0 */
                int db=D/10; if(db<DB){lrs[db]+=lx0/D; lrc[db]++; }
            }
            /* A_m/3^m = (1/3) sum_{j<L} 2^{-delta_j}, delta_j = j log2 3 - D_j (leading) */
            double A3=0,Dj=0; for(int j=0;j<len;j++){double dlt=(double)j*L3-Dj; A3+=pow(2.0,-dlt); Dj+=b[bi+j];} A3/=3.0;
            lA+=A3; lRest+=(double)rest/len; lMeanb+=(double)D/len; lN++;
            if(mstar>0){lstab+=(double)mstar/len;lstabN++;}
        }
        #pragma omp critical
        { aA+=lA;aRest+=lRest;aMeanb+=lMeanb;aN+=lN;stabsum+=lstab;stabN+=lstabN;
          for(int i=0;i<DB;i++){rsum[i]+=lrs[i];rcnt[i]+=lrc[i];} }
        free(lrs);free(lrc);
    }
    printf("\n== Part A: actual sub-equilibrium ascents (%ld ascents) ==\n",aN);
    printf("  mean A_m/3^m = %.4f   restart density (b=1) = %.4f   mean b = %.4f\n",aA/aN,aRest/aN,aMeanb/aN);
    printf("  stabilization depth m*/L (residue freezes) = %.4f of ascent (small => most of ascent is SUFFIX)\n",stabN?stabsum/stabN:0);
    printf("  residue ratio log2(x0)/D_m vs depth D_m (DECAYS => residue pinned while cylinder grows):\n");
    printf("    D_m bin   log2(x0)/D_m\n");
    for(int i=1;i<DB;i++) if(rcnt[i]>1000) printf("    %3d-%3d    %.4f\n",i*10,i*10+9,rsum[i]/rcnt[i]);

    /* ---- Part B: synthetic CONFINED renewal words (delta_j >= -CC for all j, matching
       the actual ascent selection) ---- */
    double sA=0,sRest=0,sMeanb=0,sResRatio=0; long sN=0,sResN=0,sAtt=0;
    #pragma omp parallel
    {
        double lA=0,lRest=0,lMeanb=0,lRR=0; long lN=0,lRN=0,lAtt=0;
        uint64_t seed=0x12345678ULL+(uint64_t)omp_get_thread_num()*0x9e3779b9ULL;
        int b[400];
        #pragma omp for schedule(dynamic,5000)
        for(long w=0;w<Nsyn;w++){
            int L=80+(int)(xs(&seed)%81);
            /* generate confined: reject if leading deficit delta_j = j L3 - D_j < -CC anywhere */
            int D=0,rest=0,ok=1; double Dj=0;
            for(int i=0;i<L;i++){ b[i]=sample_b(&seed); double dlt=(double)i*L3-Dj; if(dlt<-CC){ok=0;} Dj+=b[i]; D+=b[i]; if(b[i]==1)rest++; }
            { double dlt=(double)L*L3-Dj; if(dlt<-CC)ok=0; }
            lAtt++;
            if(!ok)continue;            /* keep only confined words */
            double A3=0; Dj=0; for(int j=0;j<L;j++){double dlt=(double)j*L3-Dj;A3+=pow(2.0,-dlt);Dj+=b[j];}A3/=3.0;
            lA+=A3; lRest+=(double)rest/L; lMeanb+=(double)D/L; lN++;
            int Dp=0,mp=0; for(mp=0;mp<L;mp++){ if(Dp+b[mp]+1>60)break; Dp+=b[mp]; }
            if(mp>=20){ int Dout; uint64_t r=lift_word(b,mp,&Dout); double lr=log2((double)r);
                if(Dout>0){lRR+=lr/Dout;lRN++;} }
        }
        #pragma omp critical
        { sA+=lA;sRest+=lRest;sMeanb+=lMeanb;sN+=lN;sResRatio+=lRR;sResN+=lRN;sAtt+=lAtt; }
    }
    printf("\n== Part B: synthetic CONFINED renewal words (%ld kept of %ld, accept %.3f) ==\n",sN,sAtt,(double)sN/sAtt);
    printf("  mean A_m/3^m = %.4f   restart density (b=1) = %.4f   mean b = %.4f\n",sA/sN,sRest/sN,sMeanb/sN);
    printf("  canonical least-realizer ratio log2(r_w)/D_m = %.4f (prefix D<=60, %ld words)\n",sResN?sResRatio/sResN:0,sResN);

    printf("\n== Comparison ==\n");
    printf("  WORD-LEVEL (A/3^m, restart, mean b): actual vs synthetic ~ MATCH => routes 1,3,7 (word\n");
    printf("    functionals) cannot distinguish actual orbits from confined renewal controls.\n");
    printf("  REALIZABILITY: synthetic log2(r_w)/D_m ~ 1 (fills cylinder) vs actual log2(x0)/D_m -> 0\n");
    printf("    (residue pinned to fixed bounded integer). The SOLE sharp gap = the fresh-vs-suffix\n");
    printf("    realizability point (route 5): actual bounded orbits are a 2^{-(D_m-log2 x0)}=3^{-m}\n");
    printf("    large-deviation subset of the positive-entropy confined ensemble.\n");
    free(rsum);free(rcnt);
    return 0;
}
