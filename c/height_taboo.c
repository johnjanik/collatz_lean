/*
 * height_taboo.c -- astit_6 "post-exit taboo" decisive computation (#A,#B,#C).
 *
 * #4 (height_cocycle.c) found: consecutive excursion amins strongly correlated (0.82) yet ZERO of
 * 689301 critical (amin<=6) excursions are followed by another. Question (astit_6): is the mechanism
 * a VALUATION anti-tilt -- after a critical exit the next floor's excursion has post-exit pressure
 * M_post(1)<1 (subcritical wrt the C_6 threshold) -- or something else (e.g. a SCALE/descent effect:
 * after squaring, the orbit cannot immediately re-square)?
 *
 * For each orbit we list high-regime excursions in order, each with: floor octave, amin, and the
 * ascent valuation b-histogram (floor->peak). Conditioned on the PREVIOUS excursion being 6-critical,
 * we accumulate the next excursion's: (A) ascent b-law p_post_b, pressure M_post(1)=sum p_b 3*2^{-b};
 * (C) amin distribution + margin (amin_next-6) + octave drop (oct_i - oct_{i+1}). Control: excursions
 * after a NON-critical excursion (p_gen_b, M_gen(1)). Generic forward law is 2^{-b} with M(1)=1.
 *
 *   M_post(1) < 1  => post-exit valuation anti-tilted/subcritical  => taboo is a VALUATION mechanism.
 *   M_post(1) ~ 1 but large octave drop / amin margin => taboo is a SCALE/descent mechanism instead.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o height_taboo height_taboo.c -lm
 * Run:     ./height_taboo [N]   (default 30)
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static const double L3=1.5849625007211562;
static int v2u(u128 t){int c=0;while((t&1)==0){t>>=1;c++;}return c;}
#define UF 4096ULL
#define MAXE 256
#define BMAX 16

int main(int argc,char**argv){
    int N=(argc>1)?atoi(argv[1]):30;
    long bpost[BMAX]={0}, bgen[BMAX]={0};           long npost=0,ngen=0;
    long aminhist_post[40]={0};                      /* amin_next given prev critical, bin=floor(amin) */
    double min_margin=1e9; long octdrop_sum=0, octdrop_n=0; long n_next_crit=0, n_prev_crit=0;
    #pragma omp parallel
    {
        long lbp[BMAX]={0},lbg[BMAX]={0}; long lnp=0,lng=0; long lah[40]={0};
        double lmin=1e9; long lods=0,lodn=0,lnc=0,lpc=0;
        #pragma omp for schedule(dynamic,100000)
        for(u64 n=257;n<(1ULL<<N);n+=2){
            u128 a=n; double w=0,uu=log2((double)n),runmin=uu,curmax=uu; u128 Vf=n,Pc=n;
            /* per-excursion: floor value, peak value, ascent b-hist */
            double e_amin[MAXE]; int e_oct[MAXE]; int e_bh[MAXE][BMAX]; int ne=0;
            int curbh[BMAX]; for(int i=0;i<BMAX;i++)curbh[i]=0; int ascending=1; u128 peakval=n;
            int steps=0;
            while(a!=1 && steps<100000){
                u128 t=3*a+1;int b=v2u(t);u128 an=t>>b;
                /* accumulate ascent b's: while still below the current excursion peak */
                if(ascending){ int bb=b;if(bb>=BMAX)bb=BMAX-1; curbh[bb]++; }
                if(an>peakval){ peakval=an; } else { ascending=0; } /* past local peak => stop ascent count */
                a=an; w+=(double)b-L3; uu=log2((double)n)-w;
                if(a<Vf){
                    if(Pc>Vf && Vf>=UF && ne<MAXE){
                        e_amin[ne]=log2((double)Vf*(double)Vf/(double)Pc);
                        int vb=63;{u64 tt=(u64)Vf;while(tt>1){tt>>=1;vb--;}}e_oct[ne]=63-vb;
                        for(int i=0;i<BMAX;i++)e_bh[ne][i]=curbh[i];
                        ne++;
                    }
                    Vf=a;Pc=a; for(int i=0;i<BMAX;i++)curbh[i]=0; ascending=1; peakval=a;
                } else if(a>Pc)Pc=a;
                if(uu<=runmin)runmin=uu; else if(uu>curmax)curmax=uu;
                steps++;
            }
            for(int e=0;e+1<ne;e++){
                int prevcrit=(e_amin[e]<=6.0);
                /* next excursion e+1 b-law */
                for(int i=1;i<BMAX;i++){ if(prevcrit)lbp[i]+=e_bh[e+1][i]; else lbg[i]+=e_bh[e+1][i]; }
                if(prevcrit){ lpc++;
                    int ab=(int)e_amin[e+1]; if(ab<0)ab=0; if(ab<40)lah[ab]++;
                    double margin=e_amin[e+1]-6.0; if(margin<lmin)lmin=margin;
                    int drop=e_oct[e]-e_oct[e+1]; lods+=drop; lodn++;
                    if(e_amin[e+1]<=6.0)lnc++;
                }
            }
        }
        #pragma omp critical
        { for(int i=0;i<BMAX;i++){bpost[i]+=lbp[i];bgen[i]+=lbg[i];}
          for(int i=0;i<40;i++)aminhist_post[i]+=lah[i];
          if(lmin<min_margin)min_margin=lmin; octdrop_sum+=lods;octdrop_n+=lodn;
          n_next_crit+=lnc;n_prev_crit+=lpc; }
    }
    /* normalize b-laws */
    long tp=0,tg=0; for(int i=1;i<BMAX;i++){tp+=bpost[i];tg+=bgen[i];}
    double Mpost=0,Mgen=0, p1post=0,p1gen=0;
    printf("height_taboo: post-exit valuation law after a 6-critical excursion (seeds<2^%d)\n\n",N);
    printf("  b :  p_post(after crit)   p_gen(after non-crit)   2^-b (generic)\n");
    for(int b=1;b<=7;b++){ double pp=(double)bpost[b]/tp, pg=(double)bgen[b]/tg;
        printf("  %d :  %.4f               %.4f                  %.4f\n",b,pp,pg,pow(2.0,-b));
        Mpost+=pp*3*pow(2.0,-b); Mgen+=pg*3*pow(2.0,-b); if(b==1){p1post=pp;p1gen=pg;} }
    printf("\n  p_post(b=1)=%.4f vs p_gen(b=1)=%.4f vs critical-tilt 0.75 vs generic 0.5\n",p1post,p1gen);
    printf("  POST-EXIT PRESSURE M_post(1)=sum p_post_b*3*2^-b = %.4f   (control M_gen(1)=%.4f; generic=1.0)\n",Mpost,Mgen);
    printf("  => M_post(1)<1 means post-exit excursion is SUBcritical (valuation anti-tilt mechanism).\n");
    printf("\n  #C MARGIN/SCALE (next excursion after a 6-critical one, %ld cases):\n",n_prev_crit);
    printf("     next amin<=6 count = %ld (taboo: should be 0)\n",n_next_crit);
    printf("     min margin (amin_next - 6) = %.4f  (positive => deterministic margin theorem)\n",min_margin);
    printf("     mean octave drop oct_i - oct_{i+1} = %.2f  (large => SCALE/descent mechanism)\n",
        octdrop_n?(double)octdrop_sum/octdrop_n:0);
    printf("     next-amin distribution [floor(amin)]: ");
    for(int i=6;i<20;i++) if(aminhist_post[i]) printf("%d:%ld ",i,aminhist_post[i]); printf("\n");
    return 0;
}
