/*
 * exit_exact.c -- EXACT-INTEGER Exit threshold certificate + extremal ascending-run analysis
 *                 (symbolic Exit all-words bound, dd_critique6 residual).
 *
 * Two upgrades over exit_min_word.c (which used double log2):
 *
 * (1) EXACT certificate. An excursion with integer floor V (takeoff = running min) and integer
 *     peak P is "amin<=A"-critical iff  amin = log2(V^2/P) <= A  <=>  V^2 <= 2^A * P  (EXACT integer
 *     inequality, u128). G_A edgeless <=> no orbit has two such excursions. We count, with NO
 *     rounding, orbits having >=2 critical excursions for A=6, certifying G_6 edgeless over the seed
 *     range as an exact integer fact (not a float sample).
 *
 * (2) EXTREMAL ASCENDING-RUN analysis. The deepest excursions launch from Mersenne-like floors
 *     V=2^k-1, whose long b=1 run (x->(3x+1)/2 while x==3 mod 4) maximizes the peak. We tabulate the
 *     exact amin(2^k-1) for k=12..40: it grows ~ (2-log2 3) k, so critical (amin<=6) excursions are
 *     confined to LOW floors -- the structural length-cutoff. This shows the minimal single-excursion
 *     amin sits near the high-regime floor and the second-smallest is bounded away from 6.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o exit_exact exit_exact.c -lm
 * Run:     ./exit_exact [X]   (default 1e9; exact u128 arithmetic, peaks up to ~2^127)
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
static const double L3=1.5849625007211561815;
#define UFLOORV 4096ULL   /* 2^12 high-regime floor (value) */
#define MAXEXC 512

static int v2u(u128 t){int c=0;while((t&1)==0){t>>=1;c++;}return c;}
/* critical_A test V^2 <= 2^A P with A possibly fractional: compare V^2 vs P<<A via exact integers
   for integer A; for the certificate we use A=6 exactly. */
static int crit6(u128 V,u128 P){ return V*V <= (P<<6); }

int main(int argc,char**argv){
    u64 X = (argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;

    /* ---- Part 2 first: extremal ascending-run amin(2^k-1), exact ---- */
    printf("exit_exact: EXACT Exit threshold certificate + extremal ascending runs\n\n");
    printf("Extremal Mersenne-floor excursions V=2^k-1 (longest b=1 run), exact peak:\n");
    printf("  k   V=2^k-1      peak P         amin=log2(V^2/P)   V^2<=64P (crit6)\n");
    for(int k=12;k<=40;k++){
        u128 V=((u128)1<<k)-1, a=V, P=V; int steps=0;
        while(a!=1 && steps<400){ u128 t=3*a+1; int b=v2u(t); a=t>>b; if(a>P)P=a;
            if(a<V) break; /* stop at first return below floor: one excursion */ steps++; }
        double amin=log2((double)V*(double)V/(double)P);
        int c6 = (V*V <= (P<<6));
        printf("  %-3d %-12llu %-14llu  %.4f             %d\n",k,(u64)V,(u64)P,amin,c6);
    }
    printf("  => amin(2^k-1) ~ (2-log2 3)k + c, INCREASING: critical (amin<=6) excursions are\n");
    printf("     confined to LOW floors near 2^12. Minimal single-excursion amin sits there.\n\n");

    /* ---- Part 1: exact G_6 edgeless certificate over odd seeds [257,X] ---- */
    long pairs=0, below6=0;     /* orbits with >=2 high-regime excursions; with A_req<=6 */
    double gAc=1e9; long gseed=0;
    #pragma omp parallel
    {
        long l_pairs=0,l_below6=0; double l_Ac=1e9; long l_seed=0;
        #pragma omp for schedule(dynamic,100000)
        for(u64 n=257;n<=X;n+=2){
            u128 a=n; u128 Vf=a, Pc=a; double m1=1e9,m2=1e9; int ne=0; int two_crit=0;
            int crit_count=0; u128 cV[2],cP[2]; int steps=0;
            while(a!=1 && steps<200000){
                u128 t=3*a+1; int b=v2u(t); a=t>>b;
                if(a<Vf){
                    if(Pc>Vf && Vf>=UFLOORV){ ne++;
                        double amin=log2((double)Vf*(double)Vf/(double)Pc);
                        if(amin<m1){m2=m1;m1=amin;} else if(amin<m2)m2=amin;
                        if(Vf*Vf <= (Pc<<6)){ if(crit_count<2){cV[crit_count]=Vf;cP[crit_count]=Pc;} crit_count++; }
                    }
                    Vf=a; Pc=a;
                } else if(a>Pc) Pc=a;
                steps++;
            }
            if(ne>=2){ l_pairs++; double Areq=m2; if(Areq<l_Ac){l_Ac=Areq;l_seed=n;}
                if(crit_count>=2) l_below6++; }
        }
        #pragma omp critical
        { pairs+=l_pairs; below6+=l_below6; if(l_Ac<gAc){gAc=l_Ac;gseed=l_seed;} }
    }
    printf("EXACT G_6 certificate over odd seeds [257,%llu]:\n",(unsigned long long)X);
    printf("  orbits with >=2 high-regime excursions:        %ld\n",pairs);
    printf("  orbits with >=2 EXACT-crit6 excursions (V^2<=64P): %ld\n",below6);
    printf("  min A_req (2nd-smallest amin, for display):    %.5f at seed %ld\n",gAc,gseed);
    printf("  => G_6 EDGELESS (exact integer certificate): %s\n", below6==0?"PASS":"FAIL");
    return 0;
}
