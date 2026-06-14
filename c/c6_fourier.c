/*
 * c6_fourier.c -- Computation A (astit_1 / sparse_target_inverse_theorem.tex).
 *
 * Question: does a LOW-MODULUS character detect the critical launch-floor set C_A?
 * The low-modulus Fourier content of 1_{C_A(N)} on Z/2^N (frequencies xi = j*2^{N-q}) EQUALS the
 * DFT of C_A's residue distribution mod 2^q. So we measure the maximal nontrivial character
 * correlation
 *     rho_q = max_j | (1/K) sum_{V in C_A} omega^{jV} |,   omega = e^{2 pi i / 2^q},
 * over informative j (excluding the pure-oddness character j=2^{q-1}, which is trivially 1 because
 * every V is odd), for q=2..8; and likewise mod 3^s (s=1..3). These are EXACTLY the characters the
 * H23a certificate (mod 2^r 3^s) can act on.
 *
 * Reference noise floor: a uniform-random K-subset of the odd residues has E|correlation| ~ 1/sqrt(K).
 *   rho_q ~ 1/sqrt(K)  =>  FLAT (no low-modulus character sees C_A) => bounded-Q certificate is
 *                          SILENT on C_6; pivot needs the hybrid archimedean/2-adic object.
 *   rho_q ~ 1          =>  STRUCTURED low-modulus character => certificate route viable.
 *
 * We do this for A in {6,8,10} (sample size grows with A; same type of set) and report stability of
 * the dominant frequency across dyadic octaves.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o c6_fourier c6_fourier.c -lm
 * Run:     ./c6_fourier [N]   (odd V in [2^12, 2^N], default 34)
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
static int v2u(u128 t){int c=0;while((t&1)==0){t>>=1;c++;}return c;}

#define QMAX 8          /* test mod 2^q, q=2..8  */
#define SMAX 3          /* test mod 3^s, s=1..3  */
#define NA 3            /* A in {6,8,10} */
static int Avals[NA]={6,8,10};

int main(int argc,char**argv){
    int N=(argc>1)?atoi(argv[1]):34;
    u64 LO=4096, HI=(u64)1<<N;
    /* residue histograms: hist2[a][q][res], hist3[a][s][res]; counts K[a]; per-octave dominant */
    long (*hist2)[QMAX+1][256] = calloc(NA,sizeof *hist2);
    long (*hist3)[SMAX+1][32]  = calloc(NA,sizeof *hist3);
    long K[NA]={0};
    /* per-octave residue mod 16 histogram for stability check (A=10) */
    static long oct_hist[64][16];
    for(int b=0;b<64;b++) for(int r=0;r<16;r++) oct_hist[b][r]=0;

    #pragma omp parallel
    {
        long (*lh2)[QMAX+1][256] = calloc(NA,sizeof *lh2);
        long (*lh3)[SMAX+1][32]  = calloc(NA,sizeof *lh3);
        long lK[NA]={0};
        static long loct[64][16];
        for(int b=0;b<64;b++) for(int r=0;r<16;r++) loct[b][r]=0;
        #pragma omp for schedule(dynamic,200000)
        for(u64 V=LO|1; V<HI; V+=2){
            u128 a=V,P=V; int steps=0;
            while(steps<2000){ u128 t=3*a+1; int b=v2u(t); a=t>>b; if(a>P)P=a; if(a<(u128)V)break; steps++; }
            u128 V2=(u128)V*(u128)V;
            for(int ai=0;ai<NA;ai++){
                if(V2 <= (P<<Avals[ai])){
                    lK[ai]++;
                    for(int q=2;q<=QMAX;q++) lh2[ai][q][V&((1u<<q)-1)]++;
                    int r3=1; for(int s=1;s<=SMAX;s++){ r3*=3; lh3[ai][s][(u64)V % r3]++; }
                    if(ai==2){ int vb=63; {u64 t=V; while(t>1){t>>=1;vb--;}} vb=63-vb; if(vb<64) loct[vb][V&15]++; }
                }
            }
        }
        #pragma omp critical
        {
            for(int ai=0;ai<NA;ai++){ K[ai]+=lK[ai];
                for(int q=2;q<=QMAX;q++) for(int r=0;r<(1<<q);r++) hist2[ai][q][r]+=lh2[ai][q][r];
                int r3=1; for(int s=1;s<=SMAX;s++){ r3*=3; for(int r=0;r<r3;r++) hist3[ai][s][r]+=lh3[ai][s][r]; }
            }
            for(int b=0;b<64;b++) for(int r=0;r<16;r++) oct_hist[b][r]+=loct[b][r];
        }
        free(lh2);free(lh3);
    }

    printf("c6_fourier: low-modulus character detection of C_A (odd V in [2^12,2^%d))\n",N);
    printf("noise floor for K points ~ 1/sqrt(K). rho~1/sqrt(K)=FLAT, rho~1=STRUCTURED.\n\n");
    for(int ai=0;ai<NA;ai++){
        long Kk=K[ai]; double floor_=1.0/sqrt((double)Kk);
        printf("=== A=%d : K=%ld critical floors, noise floor 1/sqrt(K)=%.4f ===\n",Avals[ai],Kk,floor_);
        printf("  mod 2^q: #occupied / launcher-classes(2^{q-2}), entropy H_q / (q-2)[=1 if flat-on-launchers],\n");
        printf("           residualRho = max char corr over j NOT a mod-4 lift (the structure beyond V=3 mod4)\n");
        for(int q=2;q<=QMAX;q++){
            int M=1<<q; int launchers=(q>=2)?(1<<(q-2)):1;  /* odd residues =3 mod 4 */
            int occ=0; double Hq=0;
            for(int r=0;r<M;r++){ if(hist2[ai][q][r]){ occ++; double p=(double)hist2[ai][q][r]/Kk; Hq-=p*log2(p);} }
            /* residual: max |c_j| over j whose frequency is NOT k/4 (exclude mod-4 lifts j in {M/4,M/2,3M/4}) */
            double resrho=0; int resj=0;
            for(int j=1;j<M;j++){
                if(j==M/4||j==M/2||j==3*M/4) continue;  /* mod-4 lift characters */
                double cr=0,ci=0;
                for(int r=0;r<M;r++){ if(!hist2[ai][q][r])continue;
                    double ang=2*M_PI*j*r/M; cr+=hist2[ai][q][r]*cos(ang); ci+=hist2[ai][q][r]*sin(ang); }
                double mag=sqrt(cr*cr+ci*ci)/Kk; if(mag>resrho){resrho=mag;resj=j;}
            }
            printf("    q=%d (mod %4d): occ=%d/%d (%.2f), H_q=%.2f bits (H/(q-2)=%.2f), residualRho=%.4f at j=%d %s\n",
                q,M,occ,launchers,(double)occ/launchers,Hq,(q>2)?Hq/(q-2):0,resrho,resj,
                resrho>3*floor_?"<- residual structure":"residual flat");
        }
        printf("  mod 3^s : max nontrivial char correlation\n");
        int r3=1;
        for(int s=1;s<=SMAX;s++){ r3*=3; double best=0; int bestj=0;
            for(int j=1;j<r3;j++){ double cr=0,ci=0;
                for(int r=0;r<r3;r++){ if(!hist3[ai][s][r])continue;
                    double ang=2*M_PI*j*r/r3; cr+=hist3[ai][s][r]*cos(ang); ci+=hist3[ai][s][r]*sin(ang); }
                double mag=sqrt(cr*cr+ci*ci)/Kk; if(mag>best){best=mag;bestj=j;} }
            printf("    s=%d (mod %d): rho=%.4f at j=%d  [floor %.4f] %s\n",
                s,r3,best,bestj,floor_, best>3*floor_?"<-- structured?":"flat");
        }
        /* show the mod-8 residue counts (over the 4 odd classes) for eyeballing */
        printf("  mod 8 odd-residue counts [1,3,5,7]: %ld %ld %ld %ld (uniform=%.1f)\n\n",
            hist2[ai][3][1],hist2[ai][3][3],hist2[ai][3][5],hist2[ai][3][7],Kk/4.0);
    }
    /* per-octave stability (A=10): dominant mod-16 odd residue per octave */
    printf("=== per-octave stability (A=10), mod-16 odd-residue counts [1,3,5,7,9,11,13,15] ===\n");
    for(int b=12;b<N;b++){ long tot=0; for(int r=1;r<16;r+=2)tot+=oct_hist[b][r]; if(!tot)continue;
        printf("  octave %2d (K=%3ld): ",b,tot);
        for(int r=1;r<16;r+=2) printf("%2ld ",oct_hist[b][r]); printf("\n"); }
    printf("\nVERDICT: if every rho_q ~ 1/sqrt(K) (flat) and octave residues ~uniform => NO low-modulus\n");
    printf("character sees C_6; the bounded-Q (H23a) certificate is SILENT; pivot needs hybrid object.\n");
    free(hist2);free(hist3);
    return 0;
}
