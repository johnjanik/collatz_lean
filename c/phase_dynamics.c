/*
 * phase_dynamics.c -- conditional phase dynamics & the rank-1 obstruction (pvt_14)
 *
 * The live rigidity carrier is the Archimedean x2,x3 phase (natural-log model, so that
 * x2 = +ln2 and x3 = +ln3 are both nontrivial on R/Z):
 *     theta_m = D_m ln2 - m ln3 (mod 1),
 * a skew rotation driven by the valuation word:
 *     theta_{m+1} = theta_m + (b_m ln2 - ln3) (mod 1) = theta_m + ln(2^{b_m}/3).
 * pvt_14's decisive test: is b_m INDEPENDENT of theta_m (=> genuine entropy-spreading
 * phase, the favourable x2,x3-like case) or is there a PHASE-DEPENDENT SELECTION RULE
 * Pr(b_m=j | theta_m in I) varying with I (=> structured obstruction)?
 *
 * We measure, along maximal sub-equilibrium ascents, at several dyadic phase scales:
 *   - per-bin valuation law Pr(b | theta in I), its mean E[b|I] and spread across bins,
 *   - mutual information I(b ; theta-bin) in bits  (0 = independence = free spreading),
 *   - conditional entropy H(b | theta-bin) vs H(b).
 * Also reports the rank-1 structure: each Syracuse step advances the x3-coordinate by
 * EXACTLY one ln3 (deterministic) while the x2-coordinate advances by b_m ln2 (the word
 * entropy).  The phase is x2-rich, x3-rigid -- the precise reason approximate x2,x3
 * equivariance is hard.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o phase_dynamics phase_dynamics.c -lm
 * Usage:   ./phase_dynamics [X]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
static const double L3=1.5849625007211561815;   /* log2 3 */
static const double LN2=0.6931471805599453;
static const double LN3=1.0986122886681098;
#define UF 12.0
#define CC 2.0
#define A 7          /* valuation cap */
#define BB 64        /* finest phase bins */

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("phase_dynamics: X=%llu threads=%d (Archimedean phase theta=D ln2 - m ln3, sub-eq ascents)\n",
        (unsigned long long)X,nth);
    /* joint count cnt[bin][b], bin in 0..BB-1, b in 1..A (cap), index b at A+1 width */
    int64_t (*cnt)[A+1]=calloc(BB*(A+1),8);

    #pragma omp parallel
    {
        int64_t (*lc)[A+1]=calloc(BB*(A+1),8);
        static __thread int b[300000]; static __thread double u[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; u[0]=log2((double)s);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=log2((double)s)-w;x=t;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<80)continue;
            int pk=bi; for(int t=bi;t<=bj;t++)if(u[t]>u[pk])pk=t;
            /* phase theta_m = frac(D_m ln2 - m ln3), D_m relative to ascent start.
               (constant offset from start cancels mod 1 for independence/MI; for the phase
                value we anchor at the ascent start: m'=t-bi, D'=running.) */
            double D=0;
            for(int t=bi;t<pk;t++){ int mm=t-bi;
                double ph=D*LN2 - (double)mm*LN3; double fr=ph-floor(ph);
                int bin=(int)(fr*BB); if(bin<0)bin=0; if(bin>=BB)bin=BB-1;
                int bv=b[t]>A?A:b[t]; lc[bin][bv]++;
                D+=b[t];
            }
        }
        #pragma omp critical
        { for(int i=0;i<BB;i++)for(int j=0;j<=A;j++)cnt[i][j]+=lc[i][j]; }
        free(lc);
    }

    /* global marginal P(b) and H(b) */
    int64_t cb[A+1]; memset(cb,0,sizeof cb); int64_t tot=0;
    for(int i=0;i<BB;i++)for(int j=0;j<=A;j++){cb[j]+=cnt[i][j];tot+=cnt[i][j];}
    double Hb=0,meanb=0; for(int j=0;j<=A;j++)if(cb[j]){double p=(double)cb[j]/tot;Hb-=p*log2(p);meanb+=(double)j*p;}
    printf("\n  samples=%lld  global E[b]=%.4f  H(b)=%.4f bits\n",(long long)tot,meanb,Hb);

    /* multi-scale: aggregate BB bins into B groups */
    printf("\n  phase scale   I(b;theta) bits   H(b|theta) bits   maxTV(P(b|I),P(b))   E[b|I] range\n");
    for(int B=8;B<=BB;B*=2){ int per=BB/B;
        double MI=0,Hcond=0,maxTV=0,emin=1e9,emax=-1e9;
        for(int g=0;g<B;g++){ int64_t gc[A+1]; memset(gc,0,sizeof gc); int64_t gt=0;
            for(int s=0;s<per;s++)for(int j=0;j<=A;j++){gc[j]+=cnt[g*per+s][j];gt+=cnt[g*per+s][j];}
            if(!gt)continue; double pg=(double)gt/tot; double h=0,tv=0,em=0;
            for(int j=0;j<=A;j++)if(gc[j]){double pcond=(double)gc[j]/gt; h-=pcond*log2(pcond);
                double pj=(double)cb[j]/tot; tv+=0.5*fabs(pcond-pj); em+=(double)j*pcond;
                MI+=pg*pcond*log2(pcond/pj); }
            Hcond+=pg*h; if(tv>maxTV)maxTV=tv; if(em<emin)emin=em; if(em>emax)emax=em;
        }
        printf("   %3d bins      %.5f           %.5f         %.5f            [%.3f,%.3f] (d=%.3f)\n",
            B,MI,Hcond,maxTV,emin,emax,emax-emin);
    }
    printf("\n  I(b;theta)~0 and flat E[b|I] => valuation INDEPENDENT of phase = free entropy-spreading\n");
    printf("  (favourable: theta is a clean x2,x3-like rotation, no phase-selection obstruction).\n");

    /* rank-1 structure: per step the x3-coordinate advances by exactly one ln3 */
    printf("\n  rank-1 structure of the phase skew product:\n");
    printf("   x2-coordinate increment per step = b_m ln2  (mean %.4f, carries the word entropy H(b)=%.3f)\n",
        meanb*LN2,Hb);
    printf("   x3-coordinate increment per step = ln3 EXACTLY (deterministic, ZERO entropy)\n");
    printf("   => phase is x2-RICH, x3-RIGID: a rank-1 entropy source in the x2,x3 circle.\n");
    printf("   Effective Rudolph-Johnson needs entropy transverse to BOTH directions; Collatz\n");
    printf("   supplies it only along x2. THIS is the precise obstruction to x2,x3 equivariance.\n");
    free(cnt);
    return 0;
}
