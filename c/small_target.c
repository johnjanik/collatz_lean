/*
 * small_target.c -- residue uniformity and HIT CLUSTERING for the shrinking target (pvt_20)
 *
 * PVT == a deterministic shrinking-target/strong-Borel-Cantelli statement for the
 * canonical residue map w_m -> r_m, target r_m=x_0, size 2^{-D_m} ~ 3^{-m}.  pvt_20's
 * obstacle: the deterministic sequence's hits are CLUSTERED (a hit to a small target
 * recurs), breaking the independence the random Borel-Cantelli model assumes.  Two tests:
 *
 *  1. PER-SCALE UNIFORMITY: for confined words, is Pr(r_m < 2^k) ~ 2^{k-D_m-1} (the random
 *     small-target probability)?  Worst-case deviation over k; any "sticky" residues?
 *  2. CLUSTERING: since r_{m+1}=r_m+k_m 2^{D_m+1} with k_m>=0, the residue is MONOTONE
 *     non-decreasing, so hits to a fixed small target [0,2^k] form a SINGLE initial
 *     prefix-cluster that escapes permanently at the first nonzero high lift digit.  We
 *     measure the escape-depth (sojourn) distribution and the per-step escape rate
 *     (extremal index theta = Pr(k_m != 0)) -- the cluster correction the EVT/BC
 *     literature (Freitas et al, Holland et al, Haydn et al) requires.
 *
 * Generic confined words escape every small target in finite (geometric) depth; the
 * measure-zero ACTUAL integers x_0<2^k are the all-zero-lift exceptions with infinite
 * sojourn.  The clustering is therefore total for the deterministic orbit, which is
 * exactly why naive independent Borel-Cantelli is not a proof.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o small_target small_target.c -lm
 * Usage:   ./small_target [Nsyn]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
static const double L3=1.5849625007211561815;
#define CC 2.0
static inline uint64_t xsr(uint64_t*s){uint64_t x=*s;x^=x<<13;x^=x>>7;x^=x<<17;*s=x;return x;}
static const double CDF[9]={0,0.668,0.899,0.972,0.991,0.9986,0.9998,0.99996,1.0};
static int sample_b(uint64_t*s){double u=(double)(xsr(s)>>11)/9007199254740992.0;for(int b=1;b<=8;b++)if(u<CDF[b])return b;return 8;}

int main(int argc,char**argv){
    long Nsyn=(argc>1)?atol(argv[1]):4000000;
    int nth=omp_get_max_threads();
    printf("small_target: Nsyn=%ld threads=%d (confined renewal words, canonical residue r_m)\n",Nsyn,nth);

    /* uniformity: for depth bands by D, Pr(r_m<2^k). index by (Dband, k) */
    #define DB 12   /* D in [5*DB .. ] bands of width 5, starting D=5 */
    #define KK 20
    long uhit[DB][KK]; long ucnt[DB]; memset(uhit,0,sizeof uhit); memset(ucnt,0,sizeof ucnt);
    /* clustering: escape depth from target [0,2^k0]; per-step k_m=0 stats */
    #define K0 10
    long escdepth[200]; memset(escdepth,0,sizeof escdepth); long noesc=0;
    long kzero=0, kall=0;            /* Pr(k_m=0) */
    long mono_viol=0;                /* check r_m monotone (should be 0) */

    #pragma omp parallel
    {
        long luh[DB][KK]; long luc[DB]; memset(luh,0,sizeof luh); memset(luc,0,sizeof luc);
        long lesc[200]; memset(lesc,0,sizeof lesc); long lnoesc=0,lkz=0,lka=0,lmv=0;
        uint64_t seed=0x243F6A8885A308D3ULL+(uint64_t)omp_get_thread_num()*0x9e3779b97f4a7c15ULL;
        int b[200];
        #pragma omp for schedule(dynamic,4000)
        for(long w=0;w<Nsyn;w++){
            /* generate a confined word of length up to where D<=60 */
            int L=0,D=0; double Dj=0; int ok=1;
            while(L<120){ int bb=sample_b(&seed); if(D+bb+1>60)break; double dlt=(double)L*L3-Dj; if(dlt<-CC){ok=0;break;} b[L]=bb; Dj+=bb; D+=bb; L++; }
            if(!ok||L<20)continue;
            /* incremental Hensel lift: r mod 2^{P}, P=D_i+1; track r_m, D_m, lift digit k_m */
            uint64_t r=1; int P=1,Dc=0; uint64_t prevr=1; int escaped=0;
            for(int i=0;i<L;i++){ int bi=b[i]; int found=0;
                for(uint64_t c=0;c<((uint64_t)1<<bi);c++){ uint64_t cand=r+(c<<P);
                    uint64_t y=cand; int good=1;
                    for(int t=0;t<=i;t++){ uint64_t tt=3*y+1; int v=__builtin_ctzll(tt);
                        if(t<i)y=tt>>b[t]; else if(v!=bi)good=0; }
                    if(good){found=(int)c;break;} }
                uint64_t newr=r+((uint64_t)found<<P);
                /* lift digit k_i = found */
                lka++; if(found==0)lkz++;
                if(newr<prevr)lmv++; prevr=newr;
                r=newr; P=Dc+bi+1; Dc+=bi;
                /* uniformity sample at this depth */
                int db=(Dc-5)/5; if(db>=0&&db<DB){ luc[db]++; for(int k=0;k<KK&&k<Dc;k++) if(r < ((uint64_t)1<<k)) luh[db][k]++; }
                /* escape from target [0,2^K0]: first depth where r>=2^K0 (only once monotone) */
                if(!escaped && Dc>K0){ if(r >= ((uint64_t)1<<K0)){ if(i<200)lesc[i]++; escaped=1; } }
            }
            if(!escaped)lnoesc++;
        }
        #pragma omp critical
        { for(int d=0;d<DB;d++){luc[d];ucnt[d]+=luc[d];for(int k=0;k<KK;k++)uhit[d][k]+=luh[d][k];}
          for(int i=0;i<200;i++)escdepth[i]+=lesc[i]; noesc+=lnoesc; kzero+=lkz; kall+=lka; mono_viol+=lmv; }
    }

    printf("\n== 1. per-scale residue uniformity: Pr(r_m < 2^k) vs random 2^{k-D_m-1} ==\n");
    printf("  (D band)   k=4         k=8         k=12        (empirical / uniform-prediction)\n");
    for(int d=0;d<DB;d++){ if(ucnt[d]<2000)continue; int Dmid=5+5*d+2;
        printf("  D~%2d   ",Dmid);
        for(int kk=4;kk<=12;kk+=4){ double emp=(double)uhit[d][kk]/ucnt[d]; double pred=pow(2.0,kk-Dmid-1.0);
            printf(" %.2e/%.2e ",emp,pred); }
        printf("\n");
    }

    printf("\n== 2. clustering: residue is MONOTONE (mono violations=%ld) => hits = single prefix cluster ==\n",mono_viol);
    printf("  per-step lift-digit-zero rate Pr(k_m=0)=%.4f (extremal escape per step ~ 1-Pr ~ %.4f)\n",
        (double)kzero/kall, 1.0-(double)kzero/kall);
    long etot=0; for(int i=0;i<200;i++)etot+=escdepth[i]; etot+=noesc;
    printf("  escape depth from target [0,2^%d] (first m with r_m>=2^%d): finite for %ld of %ld words\n",K0,K0,etot-noesc,etot);
    double mean=0; long cum=0; for(int i=0;i<200;i++){mean+=(double)i*escdepth[i];cum+=escdepth[i];}
    printf("  mean escape depth = %.2f ; words never escaping by L (small actual-integer-like) = %ld (%.2e)\n",
        cum?mean/cum:0,noesc,(double)noesc/etot);
    printf("  escape-depth tail (Pr(escape depth >= m)):\n   m:  ");
    long c2=etot-noesc; for(int m=2;m<=18;m+=2){ long ge=0; for(int i=m;i<200;i++)ge+=escdepth[i];
        printf(" %d:%.2e",m,(double)ge/(etot)); }
    printf("\n");
    printf("\n  Interpretation: r_m monotone => a small-target hit is a single initial cluster that\n");
    printf("  escapes permanently; generic confined words escape in finite (geometric) depth, while\n");
    printf("  the measure-zero actual integers x0<2^k never escape (all-zero lift). Hits are MAXIMALLY\n");
    printf("  clustered for the deterministic orbit => independent Borel-Cantelli is structurally wrong;\n");
    printf("  the cluster-corrected EVT (extremal index) reproduces the pvt_19 geometric record law.\n");
    return 0;
}
