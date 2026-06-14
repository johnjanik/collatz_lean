/*
 * c6_fractal.c -- which fractal family models C_6? (astit_3).
 *
 * Computation A found C_6 is 3-adically flat with 2-adic per-bit entropy H_q/q ~ 0.58. The note
 * lists candidate families; the discriminating question is whether the 0.58 per-bit entropy is:
 *   (#5 digit-frequency, i.i.d. bits): d = H_2(p), p = 1-bit frequency;   bits independent.
 *   (#6 run-length / SFT, Markov bits): d = Markov entropy rate < H_2(p); bits correlated.
 * We measure the LOW-BIT statistics of critical floors V directly (the bits that V mod 2^q reads):
 *   - p1 = 1-bit frequency over a low window  =>  i.i.d. prediction d_iid = H_2(p1)
 *   - 2-bit Markov transition matrix          =>  Markov entropy rate h_markov (bits/bit)
 *   - run-length distribution of 1-runs and 0-runs (renewal structure)
 * and compare to the measured 0.58. If h_markov ~ 0.58 < d_iid, C_6 is a run-length/SFT 2-adic
 * fractal (family #6), the closest model and the one with a transfer-operator (Perron) structure.
 *
 * Window: bits [1, W) of V (bit 0 = LSB = 1 always, V odd; skip the octave-leading bits). Pooled
 * over critical V across octaves (the low-bit law is octave-independent = the self-similar core).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o c6_fractal c6_fractal.c -lm
 * Run:     ./c6_fractal [N]   (default 34)
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
static int v2u(u128 t){int c=0;while((t&1)==0){t>>=1;c++;}return c;}
#define W 24            /* low-bit window [1,W) */
#define NA 3
static int Avals[NA]={6,8,10};
static double H2(double p){ if(p<=0||p>=1)return 0; return -p*log2(p)-(1-p)*log2(1-p); }

int main(int argc,char**argv){
    int N=(argc>1)?atoi(argv[1]):34;
    u64 LO=4096, HI=(u64)1<<N;
    /* per-A: bit count, ones; markov transition counts t[a][b]; run-length hist (1-runs, 0-runs) */
    long ones[NA]={0}, bits[NA]={0};
    long trans[NA][2][2]; for(int a=0;a<NA;a++)for(int i=0;i<2;i++)for(int j=0;j<2;j++)trans[a][i][j]=0;
    long run1[NA][32], run0[NA][32];
    for(int a=0;a<NA;a++)for(int r=0;r<32;r++){run1[a][r]=0;run0[a][r]=0;}
    long K[NA]={0};
    #pragma omp parallel
    {
        long lones[NA]={0}, lbits[NA]={0}, lK[NA]={0};
        long ltr[NA][2][2]; for(int a=0;a<NA;a++)for(int i=0;i<2;i++)for(int j=0;j<2;j++)ltr[a][i][j]=0;
        long lr1[NA][32], lr0[NA][32];
        for(int a=0;a<NA;a++)for(int r=0;r<32;r++){lr1[a][r]=0;lr0[a][r]=0;}
        #pragma omp for schedule(dynamic,200000)
        for(u64 V=LO|1; V<HI; V+=2){
            u128 a=V,P=V; int steps=0;
            while(steps<2000){ u128 t=3*a+1; int b=v2u(t); a=t>>b; if(a>P)P=a; if(a<(u128)V)break; steps++; }
            u128 V2=(u128)V*(u128)V;
            for(int ai=0;ai<NA;ai++){
                if(V2 <= (P<<Avals[ai])){
                    lK[ai]++;
                    /* low-bit window [1,W) */
                    int prev=-1, curbit, runv=-1, runlen=0;
                    for(int bi=1;bi<W;bi++){ curbit=(int)((V>>bi)&1);
                        lbits[ai]++; lones[ai]+=curbit;
                        if(prev>=0) ltr[ai][prev][curbit]++;
                        /* run lengths */
                        if(curbit==runv) runlen++;
                        else { if(runv>=0){int rl=runlen;if(rl>31)rl=31; if(runv)lr1[ai][rl]++;else lr0[ai][rl]++;} runv=curbit;runlen=1; }
                        prev=curbit;
                    }
                    {int rl=runlen;if(rl>31)rl=31; if(runv)lr1[ai][rl]++;else lr0[ai][rl]++;}
                }
            }
        }
        #pragma omp critical
        { for(int ai=0;ai<NA;ai++){ ones[ai]+=lones[ai];bits[ai]+=lbits[ai];K[ai]+=lK[ai];
            for(int i=0;i<2;i++)for(int j=0;j<2;j++)trans[ai][i][j]+=ltr[ai][i][j];
            for(int r=0;r<32;r++){run1[ai][r]+=lr1[ai][r];run0[ai][r]+=lr0[ai][r];} } }
    }
    printf("c6_fractal: which fractal family models C_6? (low bits [1,%d) of critical V, all V<2^%d)\n",W,N);
    printf("measured target: 2-adic per-bit entropy ~0.58 (Computation A). 3-adically FLAT (c6_fourier).\n\n");
    for(int ai=0;ai<NA;ai++){
        double p=(double)ones[ai]/bits[ai]; double diid=H2(p);
        /* markov entropy rate: stationary from transitions */
        double t00=trans[ai][0][0],t01=trans[ai][0][1],t10=trans[ai][1][0],t11=trans[ai][1][1];
        double r0=t00+t01, r1=t10+t11; /* row sums */
        double P01=t01/r0,P00=t00/r0,P10=t10/r1,P11=t11/r1;
        /* stationary pi: pi0 P01 = pi1 P10 */
        double pi1=P01/(P01+P10), pi0=1-pi1;
        double hM = -(pi0*(P00>0?P00*log2(P00):0)+pi0*(P01>0?P01*log2(P01):0)
                     +pi1*(P10>0?P10*log2(P10):0)+pi1*(P11>0?P11*log2(P11):0));
        printf("=== A=%d : K=%ld critical floors, %ld bits sampled ===\n",Avals[ai],K[ai],bits[ai]);
        printf("  1-bit frequency p = %.4f  =>  i.i.d. digit dim H_2(p) = %.4f   [#5 digit-frequency]\n",p,diid);
        printf("  bit Markov P(.|0)=[%.3f %.3f] P(.|1)=[%.3f %.3f], stat pi=(%.3f,%.3f)\n",P00,P01,P10,P11,pi0,pi1);
        printf("  Markov entropy rate h = %.4f bits/bit                       [#6 run-length/SFT]\n",hM);
        printf("  vs measured per-bit entropy ~0.58. %s\n",
            fabs(hM-0.58)<fabs(diid-0.58)?"=> SFT/run-length (correlated bits) fits better":
            "=> i.i.d. digit-frequency fits better");
        printf("  1-run lengths [1..6]: "); long s1=0;for(int r=1;r<32;r++)s1+=run1[ai][r];
            for(int r=1;r<=6;r++)printf("%.3f ",(double)run1[ai][r]/s1); printf("(mean %.2f)\n",
            ({double m=0,s=0;for(int r=1;r<32;r++){m+=r*run1[ai][r];s+=run1[ai][r];}m/s;}));
        printf("  0-run lengths [1..6]: "); long s0=0;for(int r=1;r<32;r++)s0+=run0[ai][r];
            for(int r=1;r<=6;r++)printf("%.3f ",(double)run0[ai][r]/s0); printf("(mean %.2f)\n\n",
            ({double m=0,s=0;for(int r=1;r<32;r++){m+=r*run0[ai][r];s+=run0[ai][r];}m/s;}));
    }
    printf("VERDICT: family that fits = 3-adically flat (no mod-3 term) + per-bit entropy ~0.58.\n");
    printf("If h_markov<H_2(p)~0.58 and runs are geometric => RUN-LENGTH/RENEWAL 2-adic SFT (#6),\n");
    printf("a level set of the height cocycle (Perron/pressure structure), NOT a homogeneous Cantor set.\n");
    return 0;
}
