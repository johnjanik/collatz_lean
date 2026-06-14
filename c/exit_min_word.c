/*
 * exit_min_word.c -- Exit aperture-threshold certificate (dd_critique6 task 3).
 *
 * dd_critique6: the rank-function route fails; make Exit a THRESHOLD theorem. An edge A->A' in
 * G_{A_0} needs BOTH excursions A_0-critical (amin <= A_0), so the edge first appears at
 *   A_req(edge) = max(amin_1, amin_2).
 * The minimal A_0 carrying ANY edge is therefore
 *   A_c = min over orbits with >=2 high-regime excursions of (2nd-smallest amin among its excursions)
 * (the two smallest amins give the smallest max). The Exit Threshold Theorem is A_c > 6, so G_6 is
 * edgeless. This tool computes A_c exactly, exhibits the minimal-word orbit achieving it, the A_req
 * histogram, and a LENGTH-CUTOFF diagnostic (min A_req as a function of the step-gap between the two
 * minimal excursions: do short transfer words already need aperture > 6, and do longer ones need MORE?).
 *
 * Excursion decomposition identical to exit_transfer.c: floor v=runmin>=UFLOOR (high regime),
 * peak curmax, amin = 2v - curmax; A-critical iff amin <= A.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o exit_min_word exit_min_word.c -lm
 * Run:     ./exit_min_word [X]   (default 1e8)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned __int128 u128;
static const double L3=1.5849625007211561815;
#define UFLOOR 12.0
#define MAXEXC 256

static int val2u(u128 t){int c=0;while((t&1)==0){t>>=1;c++;}return c;}

int main(int argc,char**argv){
    long X = (argc>1)?strtol(argv[1],NULL,10):100000000L;
    /* global reductions */
    double g_Ac=1e9; long g_Ac_seed=0; double g_Ac_amin1=0,g_Ac_amin2=0; long g_Ac_gap=0;
    long pairs=0;                          /* #orbits with >=2 high-regime excursions */
    long hist[40]={0};                     /* A_req histogram, bin = floor(2*A_req), A_req in [0,20) */
    /* length-cutoff: min A_req bucketed by gap-steps between the two minimal excursions */
    double minAreq_by_gap[64]; long cnt_by_gap[64];
    for(int i=0;i<64;i++){minAreq_by_gap[i]=1e9;cnt_by_gap[i]=0;}
    long below6=0;                         /* orbits whose A_req <= 6 (would-be G_6 edges) */

    printf("exit_min_word: Exit aperture-threshold certificate, odd seeds in [257,%ld]\n",X);
    #pragma omp parallel
    {
        double l_Ac=1e9; long l_seed=0; double l_a1=0,l_a2=0; long l_gap=0;
        long l_pairs=0, l_below6=0, l_hist[40]={0};
        double l_minAreq_by_gap[64]; long l_cnt_by_gap[64];
        for(int i=0;i<64;i++){l_minAreq_by_gap[i]=1e9;l_cnt_by_gap[i]=0;}
        #pragma omp for schedule(dynamic,100000)
        for(long n=257;n<=X;n+=2){
            u128 a=n; double w=0.0, uu=log2((double)n);
            double runmin=uu, curmax=uu;
            double exc_amin[MAXEXC]; long exc_endstep[MAXEXC], exc_startstep[MAXEXC]; int ne=0;
            int steps=0; long curstart=0;
            while(a!=1 && steps<100000){
                u128 t=3*a+1; int b=val2u(t); a=t>>b;
                w += (double)b - L3; uu = log2((double)n) - w;
                if(uu <= runmin){
                    if(curmax > runmin+1e-9 && runmin>=UFLOOR && ne<MAXEXC){
                        exc_amin[ne]=2*runmin-curmax; exc_startstep[ne]=curstart; exc_endstep[ne]=steps; ne++;
                    }
                    runmin=uu; curmax=uu; curstart=steps;
                } else if(uu>curmax) curmax=uu;
                steps++;
            }
            if(ne<2) continue;
            l_pairs++;
            /* two smallest amins => smallest max = A_req for this orbit's best chaining pair */
            int i1=-1,i2=-1; double m1=1e9,m2=1e9;
            for(int e=0;e<ne;e++){ double am=exc_amin[e];
                if(am<m1){m2=m1;i2=i1;m1=am;i1=e;} else if(am<m2){m2=am;i2=e;} }
            double Areq=m2;            /* = max(smallest two amins) */
            long gap = (i2>i1)? (exc_startstep[i2]-exc_endstep[i1]) : (exc_startstep[i1]-exc_endstep[i2]);
            if(gap<0)gap=0;
            int hb=(int)(2*Areq); if(hb>=0&&hb<40)l_hist[hb]++;
            int gb=(int)(gap); if(gb>=64)gb=63; if(gb<0)gb=0;
            if(Areq<l_minAreq_by_gap[gb])l_minAreq_by_gap[gb]=Areq; l_cnt_by_gap[gb]++;
            if(Areq<=6.0)l_below6++;
            if(Areq<l_Ac){l_Ac=Areq;l_seed=n;l_a1=m1;l_a2=m2;l_gap=gap;}
        }
        #pragma omp critical
        {
            pairs+=l_pairs; below6+=l_below6;
            for(int i=0;i<40;i++)hist[i]+=l_hist[i];
            for(int i=0;i<64;i++){if(l_minAreq_by_gap[i]<minAreq_by_gap[i])minAreq_by_gap[i]=l_minAreq_by_gap[i];cnt_by_gap[i]+=l_cnt_by_gap[i];}
            if(l_Ac<g_Ac){g_Ac=l_Ac;g_Ac_seed=l_seed;g_Ac_amin1=l_a1;g_Ac_amin2=l_a2;g_Ac_gap=l_gap;}
        }
    }
    printf("\n  orbits with >=2 high-regime excursions: %ld\n",pairs);
    printf("  A_c = min A_req (= 2nd-smallest amin) over all such orbits = %.5f\n",g_Ac);
    printf("    achieved at seed %ld: smallest amins = %.4f, %.4f ; transfer gap = %ld steps\n",
        g_Ac_seed,g_Ac_amin1,g_Ac_amin2,g_Ac_gap);
    printf("  orbits with A_req <= 6 (would-be edges in G_6): %ld\n",below6);
    printf("  => G_6 edgeless certificate: %s (A_c %s 6)\n",
        (below6==0)?"PASS":"FAIL", (g_Ac>6.0)?">":"<=");
    printf("\n  A_req histogram (bin width 0.5):\n");
    for(int i=0;i<40;i++) if(hist[i]>0) printf("    [%.1f,%.1f): %ld\n",i*0.5,(i+1)*0.5,hist[i]);
    printf("\n  LENGTH-CUTOFF: min A_req by transfer-gap (steps between the two minimal excursions):\n");
    printf("    gap   minA_req   count\n");
    for(int i=0;i<64;i++) if(cnt_by_gap[i]>0)
        printf("    %-4d  %.4f     %ld\n",i,minAreq_by_gap[i]>1e8?-1:minAreq_by_gap[i],cnt_by_gap[i]);
    return 0;
}
