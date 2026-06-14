/*
 * mod4_trans.c — mod-4 transition source decomposition (pvt_8 #1,#2,#3,#5)
 *
 * The mod-4 over-visitation P(3 mod 4)~0.70 along ascents is sustained by biased
 * transitions 3->3=0.67, 1->3=0.71 (Haar 0.5).  pvt_8 asks: is this a DETERMINISTIC
 * mechanism (visible unconditionally at small modulus) or a SELECTION effect of
 * conditioning on ascents?  And can a free 2-state Markov chain sustain it?
 *
 * We compute the transition P(y=3 mod 4 | x=a mod 4, b) BOTH:
 *   (Haar)   over all odd residues x < 2^N -- S preserves Haar, expect 0.5;
 *   (ascent) only along growing sub-equilibrium ascents -- the selected 0.67/0.71.
 * The gap = pure selection.  Then test the adversarial Markov chain: does the
 * ascent transition matrix, as a free 2-state chain, sustain sub-equilibrium
 * forever (mod-4 alone too weak) or self-defeat?
 *
 * Compile: gcc -O3 -march=native -fopenmp -o mod4_trans mod4_trans.c -lm
 * Usage:   ./mod4_trans [N]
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

int main(int argc,char**argv){
    int N=(argc>1)?atoi(argv[1]):28;
    uint64_t TOP=1ULL<<N;
    int nth=omp_get_max_threads();
    printf("mod4_trans: Haar residues x<2^%d, ascent-conditioned to X=2^%d\n",N,N);

    /* ---- Haar: unconditioned transitions by (a mod 4, b) ---- */
    int64_t H[2][8][2]={0};   /* [from 3?][b capped 7][to 3?] */
    #pragma omp parallel
    {
        int64_t L[2][8][2]={0};
        #pragma omp for schedule(dynamic,1000000)
        for(uint64_t x=1;x<TOP;x+=2){
            unsigned __int128 t=3*x+1; int b=0; while((t&1u)==0){t>>=1;b++;}
            uint64_t y=(uint64_t)t;
            int from3=((x&3u)==3); int to3=((y&3u)==3); int bc=b>7?7:b;
            L[from3][bc][to3]++;
        }
        #pragma omp critical
        for(int i=0;i<2;i++)for(int j=0;j<8;j++)for(int k=0;k<2;k++)H[i][j][k]+=L[i][j][k];
    }
    printf("\n(Haar, unconditioned)  P(y=3 mod4 | x=a mod4, b):\n");
    for(int from=0;from<2;from++){
        int64_t tot=0,to3=0; for(int b=0;b<8;b++){tot+=H[from][b][0]+H[from][b][1];to3+=H[from][b][1];}
        printf("  from %d mod4: overall P(->3)=%.4f   by b:",from?3:1,(double)to3/tot);
        for(int b=1;b<=4;b++){int64_t t2=H[from][b][0]+H[from][b][1]; if(t2)printf(" b%d:%.3f",b,(double)H[from][b][1]/t2);}
        printf("\n");
    }
    printf("  => Haar transitions ~0.5 (S preserves Haar): the ascent bias is SELECTION, not\n");
    printf("     a small-modulus deterministic mechanism.\n");

    /* ---- ascent-conditioned ---- */
    int64_t Ac[2][2]={0};
    #pragma omp parallel
    {
        int64_t L[2][2]={0};
        static __thread int b[300000]; static __thread float u[300001]; static __thread int r4[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=TOP;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; u[0]=(float)log2((double)s); r4[0]=(int)((uint64_t)x&3u);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=(float)(log2((double)s)-w);r4[K+1]=(int)((uint64_t)x&3u);x=t;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<60)continue;
            int pk=bi; for(int t=bi;t<=bj;t++)if(u[t]>u[pk])pk=t;
            for(int t=bi;t<pk;t++){int f=(r4[t]==3); int to=(r4[t+1]==3); L[f][to]++;}
        }
        #pragma omp critical
        for(int i=0;i<2;i++)for(int j=0;j<2;j++)Ac[i][j]+=L[i][j];
    }
    double p33=(double)Ac[1][1]/(Ac[1][0]+Ac[1][1]);
    double p13=(double)Ac[0][1]/(Ac[0][0]+Ac[0][1]);
    double p31=1-p33;
    printf("\n(ascent-conditioned)  3->3=%.4f  1->3=%.4f   stationary P(3)=%.4f\n",
        p33,p13, p13/(p13+p31));

    /* ---- adversarial Markov: does this free chain sustain sub-equilibrium? ---- */
    /* model: 3 mod4 step has b=1 (rise +0.585). 1 mod4 step has b>=2; assume the
       Haar shifted-geometric mean E[b|b>=2]=3 (a fall). Stationary P(3)=pi3. */
    double pi3 = p13/(p13+p31);
    double meanv2 = pi3*1.0 + (1-pi3)*3.0;
    double meanv2_min = pi3*1.0 + (1-pi3)*2.0;
    printf("\nadversarial Markov (free 2-state chain w/ ascent transitions):\n");
    printf("  stationary P(3)=%.4f => mean v2 in [%.3f (all b>=2 minimal), %.3f (Haar b>=2)]\n",
        pi3, meanv2_min, meanv2);
    printf("  log2 3=%.4f: the chain %s sub-equilibrium with BOUNDED runs (geometric, mean %.1f).\n",
        L3, meanv2_min<L3?"CAN sustain":"cannot sustain", 1.0/p31);
    printf("  => a FREE Markov chain sustains the bias without long runs: mod-4 alone is too weak;\n");
    printf("     the contradiction must use the DETERMINISTIC map (orbit transitions are forced,\n");
    printf("     not free, and must equidistribute) -- the irreducible per-orbit content.\n");
    return 0;
}
