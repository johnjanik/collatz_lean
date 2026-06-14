/*
 * critical_words.c -- word grammar of C_6 critical excursions (dd_critique8 test B).
 *
 * For every 6-critical launch floor V (excursion peak P with V^2 <= 2^6 P), record the EXCURSION
 * WORD (the b-sequence from V until first return below V) and classify its structure:
 *   L      = word length (number of accelerated steps to first return below floor)
 *   nrun   = number of maximal b=1 (ascending) runs
 *   maxrun = longest b=1 run
 *   D      = sum b_i (2-adic valuation consumed)
 *   hbits  = peak height log2(P/V)
 *   amin   = log2(V^2/P)
 *
 * dd_critique8 hypothesis: even though word length is unbounded with the floor, the mixed-word
 * structure may have a FINITE GRAMMAR (bounded number of b=1 runs, bounded drop sizes). If nrun and
 * the drop multiset are bounded, C_6 is a finite union of "run-pattern" families -> Exit-1 sparsity
 * is combinatorial. We print the distributions of L, nrun, maxrun, and the drop-size histogram.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o critical_words critical_words.c -lm
 * Run:     ./critical_words [N]   (odd V in [2^12, 2^N], default 30)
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
    int N=(argc>1)?atoi(argv[1]):30;
    u64 LO=4096, HI=(u64)1<<N;
    long nrun_hist[64]={0}, len_hist[256]={0}, maxrun_hist[64]={0}, drop_hist[16]={0};
    long total=0; double sum_nrun=0, sum_len=0;
    /* also: count critical V whose word is a SINGLE b=1 run (pure Mersenne-type) vs multi-run */
    long pure_single=0;
    #pragma omp parallel
    {
        long l_nr[64]={0},l_len[256]={0},l_mr[64]={0},l_dr[16]={0}; long l_tot=0,l_pure=0;
        double l_snr=0,l_slen=0;
        #pragma omp for schedule(dynamic,200000)
        for(u64 V=LO|1; V<HI; V+=2){
            u128 a=V,P=V; int steps=0;
            int nrun=0,maxrun=0,currun=0,inrun=0; int Lword=0; int drops[256]; int nd=0;
            while(steps<4000){
                u128 t=3*a+1; int b=v2u(t); a=t>>b; Lword++;
                if(b==1){ if(!inrun){inrun=1;currun=1;nrun++;} else currun++; if(currun>maxrun)maxrun=currun; }
                else { inrun=0; if(nd<256)drops[nd++]=b; }
                if(a>P)P=a;
                if(a<(u128)V) break;
                steps++;
            }
            if((u128)V*(u128)V <= (P<<6)){
                l_tot++;
                int nb=nrun; if(nb>63)nb=63; l_nr[nb]++; l_snr+=nrun;
                int lb=Lword; if(lb>255)lb=255; l_len[lb]++; l_slen+=Lword;
                int mb=maxrun; if(mb>63)mb=63; l_mr[mb]++;
                for(int i=0;i<nd;i++){int d=drops[i]; if(d>15)d=15; l_dr[d]++;}
                if(nrun<=1) l_pure++;
            }
        }
        #pragma omp critical
        {
            for(int i=0;i<64;i++){nrun_hist[i]+=l_nr[i];maxrun_hist[i]+=l_mr[i];}
            for(int i=0;i<256;i++)len_hist[i]+=l_len[i];
            for(int i=0;i<16;i++)drop_hist[i]+=l_dr[i];
            total+=l_tot; pure_single+=l_pure; sum_nrun+=l_snr; sum_len+=l_slen;
        }
    }
    printf("critical_words: word grammar of C_6 (V in [2^12,2^%d)), total critical = %ld\n\n",N,total);
    printf("pure single b=1 run (Mersenne-type): %ld / %ld = %.3f\n",pure_single,total,(double)pure_single/total);
    printf("mean #b=1 runs = %.2f, mean word length = %.2f\n\n",sum_nrun/total,sum_len/total);
    printf("#b=1 runs (nrun) distribution:\n");
    for(int i=0;i<64;i++) if(nrun_hist[i]) printf("  nrun=%-2d : %ld\n",i,nrun_hist[i]);
    printf("\nlongest b=1 run (maxrun) distribution:\n");
    for(int i=0;i<64;i++) if(maxrun_hist[i]) printf("  maxrun=%-2d : %ld\n",i,maxrun_hist[i]);
    printf("\ndrop-size (b>=2) histogram across all critical words:\n");
    for(int i=2;i<16;i++) if(drop_hist[i]) printf("  b=%-2d : %ld\n",i,drop_hist[i]);
    printf("\nword length distribution (head):\n");
    for(int i=0;i<256;i++) if(len_hist[i]) printf("  L=%-3d : %ld\n",i,len_hist[i]);
    printf("\n=> bounded nrun/drops => finite grammar (Exit-1 combinatorial); unbounded => not.\n");
    return 0;
}
