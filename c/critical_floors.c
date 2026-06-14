/*
 * critical_floors.c -- structure of the 6-critical launch-floor set C_6 (dd_critique7).
 *
 * dd_critique7: Exit is NOT finite-word; restate as a SPARSE-HITTING theorem. The decisive test:
 * enumerate every 6-critical launch floor V and measure the sparsity of C_6.
 *
 * A floor V (odd, >= 2^12) "launches a 6-critical excursion" iff the forward excursion from V --
 * the trajectory until it first returns below V -- reaches peak P with amin = log2(V^2/P) <= 6,
 * i.e. the EXACT integer inequality V^2 <= 2^6 P = 64P. This is a property of V alone (independent
 * of any embedding orbit), so C_6 is intrinsically enumerable.
 *
 * For each critical V we record:
 *   k = v2(V+1)         (the Mersenne/long-run exponent: V == -1 mod 2^k)
 *   d = initial b=1 run length (= k-1 for the pure-run head)
 *   amin, h = log2(P/V), total ascending-word length to the peak.
 * and we test dd_critique7's sparsity candidate:
 *   ratio r(V) = v2(V+1)/log2(V).  Bounded below away from 0  =>  clean Mersenne sparsity (Exit-1
 *   has the form V == -1 mod 2^{k}, k >= c log2 V).  Not bounded below  =>  C_6 is more complex
 *   than pure Mersenne (mixed ascending words), and Exit-1 needs a subtler target characterization.
 * We also fit the DENSITY  #{V < 2^N : V in C_6}  ~ 2^{theta N}  (theta < 1 = sparsity exponent).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o critical_floors critical_floors.c -lm
 * Run:     ./critical_floors [N]   (enumerate odd V in [2^12, 2^N], default N=33)
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
static int v2u(u128 t){int c=0;while((t&1)==0){t>>=1;c++;}return c;}

int main(int argc,char**argv){
    int N = (argc>1)?atoi(argv[1]):33;
    u64 LO=4096, HI=(N>=64)?~0ULL:((u64)1<<N);
    /* per-log2-bin density: bin by floor(log2 V) */
    long crit_by_bin[64]={0}, all_by_bin[64]={0};
    /* ratio r=v2(V+1)/log2(V): track min over critical, and a histogram of v2(V+1) by floor bin */
    double min_ratio=1e9; u64 min_ratio_V=0;
    long ratio_hist[21]={0}; /* bin = floor(20*r), r in [0,1.05] */
    /* among critical V: how many have k=v2(V+1) >= 0.5*log2 V (near-Mersenne) vs not */
    long near_mersenne=0, far_mersenne=0;
    u64 total_crit=0;
    /* sample a few deepest (smallest amin) and a few SMALL-k critical V (counterexamples to Mersenne) */
    double min_amin=1e9; u64 min_amin_V=0; int min_amin_k=0;
    long smallk_crit=0; u64 smallk_example_V=0; int smallk_example_k=0; double smallk_example_amin=0;

    #pragma omp parallel
    {
        long l_cb[64]={0}, l_ab[64]={0}, l_rh[21]={0};
        double l_minr=1e9; u64 l_minrV=0;
        long l_near=0,l_far=0; u64 l_tc=0;
        double l_minamin=1e9; u64 l_minaminV=0; int l_minamink=0;
        long l_smallk=0; u64 l_skV=0; int l_skk=0; double l_skA=0;
        #pragma omp for schedule(dynamic,200000)
        for(u64 V=LO|1; V<HI; V+=2){
            int vb=63; { u64 t=V; while(t>1){t>>=1;vb--;} } vb=63-vb; /* floor(log2 V) */
            l_ab[vb]++;
            /* forward excursion from V: peak P until first return below V */
            u128 a=V, P=V; int steps=0, d=0, indrun=1;
            while(steps<2000){
                u128 t=3*a+1; int b=v2u(t); a=t>>b;
                if(indrun){ if(b==1) d++; else indrun=0; }
                if(a>P) P=a;
                if(a<(u128)V) break;
                steps++;
            }
            /* critical iff V^2 <= 64 P (exact) */
            if((u128)V*(u128)V <= (P<<6)){
                l_tc++; l_cb[vb]++;
                int k=v2u((u128)V+1);
                double lgV=log2((double)V), r=k/lgV;
                double amin=log2((double)V*(double)V/(double)P);
                int rb=(int)(20*r); if(rb<0)rb=0; if(rb>20)rb=20; l_rh[rb]++;
                if(r<l_minr){l_minr=r;l_minrV=V;}
                if(k >= 0.5*lgV) l_near++; else { l_far++;
                    if(l_skV==0||amin<l_skA){l_skV=V;l_skk=k;l_skA=amin;} }
                if(amin<l_minamin){l_minamin=amin;l_minaminV=V;l_minamink=k;}
            }
        }
        #pragma omp critical
        {
            for(int i=0;i<64;i++){crit_by_bin[i]+=l_cb[i];all_by_bin[i]+=l_ab[i];}
            for(int i=0;i<21;i++)ratio_hist[i]+=l_rh[i];
            if(l_minr<min_ratio){min_ratio=l_minr;min_ratio_V=l_minrV;}
            near_mersenne+=l_near; far_mersenne+=l_far; total_crit+=l_tc;
            if(l_minamin<min_amin){min_amin=l_minamin;min_amin_V=l_minaminV;min_amin_k=l_minamink;}
            smallk_crit+=l_far; if(smallk_example_V==0||(l_skV&&l_skA<smallk_example_amin)){
                smallk_example_V=l_skV;smallk_example_k=l_skk;smallk_example_amin=l_skA;}
        }
    }

    printf("critical_floors: structure of C_6 = {odd V in [2^12,2^%d): V launches 6-critical excursion}\n\n",N);
    printf("total 6-critical floors found: %llu\n\n",(unsigned long long)total_crit);
    printf("DENSITY by floor-bin (does #C_6 grow like 2^{theta b}, theta<1?):\n");
    printf("  log2V  #crit       #all          frac=crit/all     cumul#crit\n");
    long cum=0;
    for(int b=12;b<N;b++){ if(all_by_bin[b]==0)continue; cum+=crit_by_bin[b];
        printf("  %-5d  %-10ld  %-12ld  %.3e        %ld\n",
            b,crit_by_bin[b],all_by_bin[b],(double)crit_by_bin[b]/all_by_bin[b],cum); }
    /* theta estimate from successive bins: frac ~ 2^{-(1-theta) b}; slope of log2(frac) vs b */
    printf("\nSPARSITY TEST r = v2(V+1)/log2(V) for critical V:\n");
    printf("  min ratio over all critical V = %.4f at V=%llu\n",min_ratio,(unsigned long long)min_ratio_V);
    printf("  near-Mersenne (k>=0.5 log2 V): %ld   far (k<0.5 log2 V): %ld   (far/total = %.4f)\n",
        near_mersenne,far_mersenne, total_crit?(double)far_mersenne/total_crit:0);
    printf("  ratio histogram (bin=0.05):\n");
    for(int i=0;i<=20;i++) if(ratio_hist[i]>0) printf("    r in [%.2f,%.2f): %ld\n",i*0.05,(i+1)*0.05,ratio_hist[i]);
    printf("\n  deepest critical: amin=%.4f at V=%llu (k=v2(V+1)=%d, log2V=%.2f, r=%.3f)\n",
        min_amin,(unsigned long long)min_amin_V,min_amin_k,log2((double)min_amin_V),min_amin_k/log2((double)min_amin_V));
    if(smallk_example_V)
        printf("  smallest-k critical example (potential Mersenne counterexample): V=%llu k=%d amin=%.4f r=%.3f\n",
            (unsigned long long)smallk_example_V,smallk_example_k,smallk_example_amin,
            smallk_example_k/log2((double)smallk_example_V));
    printf("\n  => if min ratio bounded away from 0 AND far/total small: clean Mersenne sparsity (Exit-1).\n");
    printf("     if far/total large or min ratio ~0: C_6 is complex (mixed words), Exit-1 needs more.\n");
    return 0;
}
