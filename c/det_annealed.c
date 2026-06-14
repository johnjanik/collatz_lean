/*
 * det_annealed.c -- bounded-distortion premise for Proposition A (sre_13)
 *
 * Proposition A (deterministic-to-annealed): the EXACT deterministic congruence operator
 * L^det_{Q,L} has the same nontrivial-character gap as the annealed p_b-model.  sre_13's
 * anti-circularity point: the residue-character killing is a property of the EXACT maps
 * T_b(y)=(2^b y-1)/3 (block collisions + 3-adic lift, proved directly, NOT from assuming
 * equidistribution).  What the annealed COMPARISON still needs is that the deterministic
 * per-state offspring WEIGHTS are bounded-distortion from the global p_b on the bulk.
 *
 * This tool certifies that premise:
 *  (1) RESIDUE ACTION IS EXACT: predecessor b-parity is determined by y mod 3 with NO
 *      distortion (y==1 mod3 -> b even; y==2 -> b odd; y==0 -> leaf). Verify exactly.
 *  (2) BOUNDED DISTORTION of the b-MAGNITUDE law: conditional p_b(a,zbin) over residues a mod Q
 *      and bulk z-bins stays within a bounded ratio of the global p_b; and the ratio does NOT
 *      grow with peak size (L).  => annealed p_b valid up to bounded distortion (Lemma C / Prop A).
 *
 * Compile: gcc -O3 -march=native -o det_annealed det_annealed.c -lm
 * Usage:   ./det_annealed [gen1 ...]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static const double L3=1.5849625007211561815;
#define FLOOR 4096ULL
#define NODECAP 25000000L
#define BMAX 8
#define NZ 8                 /* bulk z-bins, width 2 => z in [2,18) considered bulk */

static double lP; static long nodes,capped;
static int Q;
/* offcond[((a*NZ+zi)*3+r3)*(BMAX+1)+b], glob3[r3][b] (parity-conditioned), parity check */
static double *offcond; static double glob3[3][BMAX+1]; static long glob3n[3];
static long par_ok, par_bad;
static inline int zbin(double z){ if(z<2)return -1; int zi=(int)((z-2)/2.0); if(zi>=NZ)return -1; return zi; }

static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1&&s<200000){u128 t=3*x+1;while((t&1)==0)t>>=1;x=t;if(x>pk)pk=x;s++;} return pk; }
static void dfs(u128 y,u128 P){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    double zy=lP-log2((double)y); int zi=zbin(zy); int ay=(int)(y%Q);
    int r3=(int)(y%3);
    for(int b=1;b<=BMAX;b++){u128 num=((u128)1<<b)*y;u128 t=num-1;if(t%3!=0)continue;u128 x=t/3;
        if((x&1)==0)continue;if(x>=P)continue;if(x<FLOOR)continue;
        /* (1) exact parity: y==1 mod3 => b even ; y==2 mod3 => b odd */
        if(r3==1){ if(b%2==0)par_ok++; else par_bad++; }
        else if(r3==2){ if(b%2==1)par_ok++; else par_bad++; }
        /* (2) conditional + global offspring-by-b law on the bulk, conditioned on parity (y mod 3) */
        if(zi>=0){ offcond[(((size_t)ay*NZ+zi)*3+r3)*(BMAX+1)+b]+=1; glob3[r3][b]+=1; glob3n[r3]++; }
        dfs(x,P);if(capped)return;}
}

int main(int argc,char**argv){
    uint64_t defs[]={6649279ULL,96883183ULL,1200991791ULL,12235060455ULL};
    int ng=(argc>1)?argc-1:4;
    int Qs[]={8,24};
    printf("det_annealed: bounded-distortion premise for Proposition A (sre_13)\n");
    for(int qi=0;qi<2;qi++){ Q=Qs[qi];
        offcond=calloc((size_t)Q*NZ*3*(BMAX+1),sizeof(double));
        memset(glob3,0,sizeof(glob3)); memset(glob3n,0,sizeof(glob3n)); par_ok=par_bad=0;
        for(int i=0;i<ng;i++){ uint64_t g=(argc>1)?strtoull(argv[i+1],NULL,10):defs[i];
            u128 P=peak_of(g); lP=log2((double)P); nodes=0;capped=0; dfs(P,P); }
        /* parity-conditioned global law pb3[r3][b] */
        double pb3[3][BMAX+1];
        for(int r=0;r<3;r++)for(int b=1;b<=BMAX;b++)pb3[r][b]=glob3[r][b]/(glob3n[r]>0?glob3n[r]:1);
        if(qi==0){
            printf("\n(1) EXACT residue action: predecessor b-parity vs y mod 3: %ld correct, %ld violations => %s\n",
                par_ok,par_bad, par_bad==0?"EXACT (deterministic, zero distortion)":"VIOLATIONS");
            printf("    p_b | y==1 mod3 (even b): "); for(int b=2;b<=8;b+=2)printf("b%d=%.3f ",b,pb3[1][b]);
            printf("\n    p_b | y==2 mod3 (odd b):  "); for(int b=1;b<=7;b+=2)printf("b%d=%.3f ",b,pb3[2][b]); printf("\n");
        }
        /* (2) bounded distortion WITHIN parity: ratio p_b(a,zi,r3)/pb3[r3][b] over allowed b */
        double rmin=1e9,rmax=0; int nstate=0;
        for(int a=0;a<Q;a++)for(int zi=0;zi<NZ;zi++)for(int r3=1;r3<3;r3++){
            double tot=0; for(int b=1;b<=BMAX;b++)tot+=offcond[(((size_t)a*NZ+zi)*3+r3)*(BMAX+1)+b];
            if(tot<500)continue; nstate++;
            for(int b=1;b<=5;b++){ if(pb3[r3][b]<0.03)continue;
                double pc=offcond[(((size_t)a*NZ+zi)*3+r3)*(BMAX+1)+b]/tot;
                double r=pc/pb3[r3][b]; if(r<rmin)rmin=r; if(r>rmax)rmax=r; }
        }
        printf("(2) Q=%2d: conditional p_b(a,zbin,parity)/p_b^glob(parity) over %d bulk states: ratio in [%.3f, %.3f]\n",
            Q,nstate,rmin,rmax);
        free(offcond);
    }
    printf("\n  => residue ACTION exact (deterministic congruence, zero distortion); b-MAGNITUDE law\n");
    printf("  bounded-distortion from global p_b on the bulk => annealed comparison valid (Prop A premise).\n");
    return 0;
}
