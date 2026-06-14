/*
 * c6_dim.c -- does C_6's 2-adic entropy dimension converge to 0.58, or creep toward 1? (astit_3)
 *
 * Computation A gave H_q/(q-2) ~ 0.58 but only to q=8 on a small pooled sample; c6_fractal then found
 * the BITS of critical V are near-generic (1-freq 0.53, Markov entropy 0.96). To resolve, collect the
 * critical floors and compute the joint residue entropy H_q = -sum p_q(a) log2 p_q(a) for q up to ~20,
 * and report the box/entropy dimension estimate d_q = (H_q - H_2)/(q-2) [removing the forced mod-4
 * launcher head]. If d_q plateaus at ~0.58 => genuine dimension-0.58 fractal. If d_q rises toward 1 =>
 * the 0.58 was a low-q transient; C_6 is near-full-dimensional (soft large-deviation level set), and
 * the O(1)/octave sparsity is the ARCHIMEDEAN rate, not a thin 2-adic fractal.
 *
 * Caveat printed inline: H_q is reliable only while 2^{d q} << K (else sample-saturated, biased LOW).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o c6_dim c6_dim.c -lm
 * Run:     ./c6_dim [N]   (default 34)
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
static int v2u(u128 t){int c=0;while((t&1)==0){t>>=1;c++;}return c;}
#define NA 3
static int Avals[NA]={10,12,14};
#define QTOP 20
#define CAP 4000000

int main(int argc,char**argv){
    int N=(argc>1)?atoi(argv[1]):34;
    u64 LO=4096, HI=(u64)1<<N;
    u64 *buf[NA]; long cnt[NA]={0};
    for(int a=0;a<NA;a++) buf[a]=malloc(CAP*sizeof(u64));
    omp_lock_t lk; omp_init_lock(&lk);
    #pragma omp parallel
    {
        u64 *lb[NA]; long lc[NA]={0};
        for(int a=0;a<NA;a++) lb[a]=malloc(200000*sizeof(u64));
        #pragma omp for schedule(dynamic,200000)
        for(u64 V=LO|1; V<HI; V+=2){
            u128 a=V,P=V; int steps=0;
            while(steps<2000){ u128 t=3*a+1; int b=v2u(t); a=t>>b; if(a>P)P=a; if(a<(u128)V)break; steps++; }
            u128 V2=(u128)V*(u128)V;
            for(int ai=0;ai<NA;ai++){
                if(V2 <= (P<<Avals[ai])){ if(lc[ai]<200000) lb[ai][lc[ai]++]=V;
                    else { omp_set_lock(&lk); for(int a2=0;a2<NA;a2++) if(cnt[a2]+lc[a2]<CAP){memcpy(buf[a2]+cnt[a2],lb[a2],lc[a2]*sizeof(u64));cnt[a2]+=lc[a2];lc[a2]=0;} omp_unset_lock(&lk);
                          if(lc[ai]<200000) lb[ai][lc[ai]++]=V; }
                }
            }
        }
        omp_set_lock(&lk); for(int a=0;a<NA;a++) if(cnt[a]+lc[a]<CAP){memcpy(buf[a]+cnt[a],lb[a],lc[a]*sizeof(u64));cnt[a]+=lc[a];} omp_unset_lock(&lk);
        for(int a=0;a<NA;a++) free(lb[a]);
    }
    omp_destroy_lock(&lk);
    printf("c6_dim: 2-adic entropy-dimension convergence of C_A (all V<2^%d)\n",N);
    printf("d_q=(H_q-H_2)/(q-2). plateau~0.58=>fractal dim 0.58; ->1=>near-generic (transient).\n");
    printf("reliable while 2^{H_q}<<K (else sample-saturated, biased LOW) -- flagged.\n\n");
    for(int ai=0;ai<NA;ai++){
        long K=cnt[ai]; printf("=== A=%d : K=%ld critical floors ===\n",Avals[ai],K);
        printf("   q   H_q     d_q=(H_q-H2)/(q-2)   2^H_q vs K (reliable?)\n");
        double H2v=0;
        for(int q=2;q<=QTOP;q++){
            long M=1L<<q; double *cntr=calloc(M,sizeof(double));
            for(long i=0;i<K;i++) cntr[buf[ai][i]&(M-1)]+=1.0;
            double H=0; for(long r=0;r<M;r++) if(cntr[r]>0){double p=cntr[r]/K; H-=p*log2(p);}
            free(cntr);
            if(q==2)H2v=H;
            double dq=(q>2)?(H-H2v)/(q-2):0;
            double eff=pow(2.0,H);
            printf("  %2d  %6.3f   %6.4f              2^H=%.0f %s\n",q,H,dq,eff,
                eff<K/8.0?"ok":"<= SAMPLE-SATURATED");
        }
        printf("\n");
    }
    printf("VERDICT: read d_q only in the 'ok' rows. If d_q keeps rising there => not a 0.58 fractal;\n");
    printf("C_6 near-generic 2-adically, sparsity = archimedean large-deviation rate (height cocycle).\n");
    for(int a=0;a<NA;a++) free(buf[a]);
    return 0;
}
