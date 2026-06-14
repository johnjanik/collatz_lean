/*
 * height_cocycle.c -- astit_5 computations #1 (height-tail exponent, octave-uniform) and
 *                     #4 (post-exit height sampling: is Exit-2 generic sparse sampling?).
 *
 * Frame: C_A = {V : h(V) >= log2 V - A} = {V : amin(V) <= A}, amin = log2(V^2/P), P=excursion peak.
 * Pressure picture (confirmed, c6_tilt): height tail Pr[h>=H] ~ 2^{-H} (Cramer root s*=1), so per
 * octave #(C_A) ~ const(A), octave-independent.
 *
 * #1 HEIGHT-TAIL BY OCTAVE: for each octave N, histogram amin of every floor V in [2^N,2^{N+1});
 *    report count(amin<=A) per octave for A=4,6,8,10,12. Check (a) octave-uniformity (count ~ const
 *    in N), (b) A-doubling (count(A+1)/count(A) ~ 2 <=> tail exponent 1 <=> Pr[h>=H]~2^{-H}).
 *
 * #4 POST-EXIT SAMPLING: for each odd SEED, simulate the orbit, list its high-regime excursions in
 *    order with their amins. Test whether consecutive excursion amins are INDEPENDENT (generic sparse
 *    sampling => deterministic Borel-Cantelli by summability) or correlated (active avoidance). Report
 *    lag-1 amin correlation, and Pr[amin_{i+1}<=6 | amin_i<=6] vs unconditional Pr[amin<=6]. If the
 *    conditional ~ unconditional (or lower) and correlation ~0, post-exit floors sample heights
 *    generically: the O(1)-per-octave rate is summable so >=2 critical excursions is a measure-zero
 *    (Borel-Cantelli) event -- which is exactly G_6 edgeless, now in height-cocycle language.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o height_cocycle height_cocycle.c -lm
 * Run:     ./height_cocycle [N]   (default 30)
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int v2u(u128 t){int c=0;while((t&1)==0){t>>=1;c++;}return c;}
#define UF 4096ULL
#define MAXE 256

int main(int argc,char**argv){
    int N=(argc>1)?atoi(argv[1]):30;
    /* #1 per-octave amin<=A counts */
    long oc[40][6]; for(int b=0;b<40;b++)for(int a=0;a<6;a++)oc[b][a]=0;
    int Avals[6]={4,6,8,10,12,14};
    /* #4 consecutive-amin stats */
    double s_x=0,s_y=0,s_xy=0,s_xx=0,s_yy=0; long npair=0;
    long n_i_crit=0, n_i_and_next_crit=0;   /* amin_i<=6 ; and amin_{i+1}<=6 */
    long n_exc=0, n_exc_crit=0;             /* all excursions; with amin<=6 (unconditional) */
    #pragma omp parallel
    {
        long loc[40][6]; for(int b=0;b<40;b++)for(int a=0;a<6;a++)loc[b][a]=0;
        double l_sx=0,l_sy=0,l_sxy=0,l_sxx=0,l_syy=0; long l_np=0;
        long l_ic=0,l_inc=0,l_ne=0,l_nec=0;
        #pragma omp for schedule(dynamic,100000)
        for(u64 n=257;n<(1ULL<<N);n+=2){
            /* #1: treat n itself as a floor (intrinsic excursion from n) -- only if n>=2^12 */
            if(n>=UF){
                u128 a=n,P=n; int st=0;
                while(st<2000){u128 t=3*a+1;int b=v2u(t);a=t>>b;if(a>P)P=a;if(a<(u128)n)break;st++;}
                double amin=log2((double)n*(double)n/(double)P);
                int vb=63;{u64 t=n;while(t>1){t>>=1;vb--;}}vb=63-vb;
                if(vb<40)for(int ai=0;ai<6;ai++) if(amin<=Avals[ai]) loc[vb][ai]++;
            }
            /* #4: full orbit, list high-regime excursions in order */
            u128 a=n; double w=0,uu=log2((double)n),runmin=uu,curmax=uu; u128 Vf=n,Pc=n;
            double amins[MAXE]; int ne=0; int steps=0;
            while(a!=1 && steps<100000){
                u128 t=3*a+1;int b=v2u(t);a=t>>b; w+=(double)b-1.5849625007211562; uu=log2((double)n)-w;
                if(a<Vf){ if(Pc>Vf && Vf>=UF && ne<MAXE){ amins[ne++]=log2((double)Vf*(double)Vf/(double)Pc);} Vf=a;Pc=a; }
                else if(a>Pc)Pc=a;
                if(uu<=runmin)runmin=uu; else if(uu>curmax)curmax=uu;
                steps++;
            }
            for(int e=0;e<ne;e++){ l_ne++; if(amins[e]<=6.0)l_nec++; }
            for(int e=0;e+1<ne;e++){ double x=amins[e],y=amins[e+1];
                l_sx+=x;l_sy+=y;l_sxy+=x*y;l_sxx+=x*x;l_syy+=y*y;l_np++;
                if(x<=6.0){ l_ic++; if(y<=6.0)l_inc++; } }
        }
        #pragma omp critical
        { for(int b=0;b<40;b++)for(int ai=0;ai<6;ai++)oc[b][ai]+=loc[b][ai];
          s_x+=l_sx;s_y+=l_sy;s_xy+=l_sxy;s_xx+=l_sxx;s_yy+=l_syy;npair+=l_np;
          n_i_crit+=l_ic;n_i_and_next_crit+=l_inc;n_exc+=l_ne;n_exc_crit+=l_nec; }
    }
    printf("height_cocycle: astit_5 #1 (tail by octave) + #4 (post-exit sampling), seeds<2^%d\n\n",N);
    printf("#1 HEIGHT-TAIL BY OCTAVE: count of floors V in octave with amin<=A (=h>=N-A):\n");
    printf("  octave |   A<=4   A<=6   A<=8  A<=10  A<=12 | doublings c(A+2)/c(A)\n");
    for(int b=12;b<N;b++){ if(!oc[b][2])continue;
        printf("   %3d   |  %5ld  %5ld  %5ld  %5ld  %5ld | %.2f %.2f %.2f\n",b,
            oc[b][0],oc[b][1],oc[b][2],oc[b][3],oc[b][4],
            oc[b][0]?(double)oc[b][2]/oc[b][0]:0, oc[b][1]?(double)oc[b][3]/oc[b][1]:0,
            oc[b][2]?(double)oc[b][4]/oc[b][2]:0); }
    printf("  (octave-uniform counts + ratio c(A+2)/c(A)~4 => per-unit-A doubling => Pr[h>=H]~2^{-H}, s*=1)\n");

    double mx=s_x/npair,my=s_y/npair;
    double cov=s_xy/npair-mx*my, vx=s_xx/npair-mx*mx, vy=s_yy/npair-my*my;
    double corr=cov/sqrt(vx*vy);
    printf("\n#4 POST-EXIT SAMPLING (consecutive excursion amins, %ld pairs):\n",npair);
    printf("  lag-1 amin correlation = %.4f  (~0 => generic independent sampling)\n",corr);
    printf("  Pr[amin<=6] unconditional          = %.3e  (%ld/%ld excursions)\n",(double)n_exc_crit/n_exc,n_exc_crit,n_exc);
    printf("  Pr[amin_{i+1}<=6 | amin_i<=6]      = %.3e  (%ld/%ld)\n",
        n_i_crit?(double)n_i_and_next_crit/n_i_crit:0,n_i_and_next_crit,n_i_crit);
    printf("  => if conditional <= unconditional and corr~0: post-exit floors sample heights\n");
    printf("     GENERICALLY; rate O(1)/octave is summable => >=2 critical excursions is a\n");
    printf("     deterministic-Borel-Cantelli measure-zero event = G_6 edgeless in height language.\n");
    return 0;
}
