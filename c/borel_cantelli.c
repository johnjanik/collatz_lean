/*
 * borel_cantelli.c — tail-event sums for the excursion height (notes_5 #37)
 *
 * The transverse walk w(t) = nu2 - log2 3 * nu3 has a negative-drift random-walk
 * heuristic.  The per-orbit max draw-up  B(n) = max_t [ w(t) - min_{s<=t} w(s) ]
 * (= log2(peak/n) for the value) controls how high an orbit rises before it is
 * pulled down.  Two Borel-Cantelli style questions:
 *
 *  (a) Tail decay:  Pr[B(n) >= b]  ~  C * rho^b ?   Geometric tail (rho<1) is the
 *      signature of a transient (negative-drift) walk.  We fit the ratio
 *      Pr[B>=b+1]/Pr[B>=b] -> rho.
 *
 *  (b) BC exponent: with Pr[B>=b] ~ rho^b and b = c*log2(n), the expected number
 *      of starts n<=X with B(n) >= c*log2 n is  sum_n n^{c log2 rho}.  This
 *      converges (=> a.s. finitely many "runaway" starts above the c-line) iff
 *      c*log2(1/rho) > 1, i.e. c > 1/log2(1/rho).  We report the critical c*.
 *      (rho=1/2 => c* = 1: peak ~ n^{2 c} so the c=1 line is peak ~ n^2.)
 *
 *  (c) Record sum: sum over b of [expected # of distinct orbits achieving a NEW
 *      excursion record >= b], the discrete BC series; convergence <=> rho<1.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o borel_cantelli borel_cantelli.c -lm
 * Usage:   ./borel_cantelli [X]
 */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
static const double LOG2_3=1.5849625007211561815;
#define BB 80   /* B(n) bins of 0.5 in log2 units -> up to 40 */

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("borel_cantelli: X=%llu threads=%d\n",(unsigned long long)X,nth);
    int64_t *H=calloc(nth*BB,sizeof(int64_t));   /* histogram of floor(2*B(n)) */
    #pragma omp parallel
    {
        int tid=omp_get_thread_num(); int64_t*h=&H[tid*BB];
        static __thread int bb[200000];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; int K=0;
            while((x&1u)==0)x>>=1;
            while(x!=1&&K<200000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}bb[K++]=b;x=t;}
            /* value ratio: log2(x_t/n) = -w(t), w=nu2-log2 3*nu3.  Peak height
               B(n)=log2(peak/n)=max_t(-w(t)) = -min_t w(t) (w(0)=0 => B>=0). */
            double w=0,mn=0;
            for(int j=0;j<K;j++){ w+=(double)bb[j]-LOG2_3; if(w<mn)mn=w; }
            double B=-mn;
            int bi=(int)(2.0*B); if(bi<0)bi=0; if(bi>=BB)bi=BB-1; h[bi]++;
        }
    }
    int64_t Hg[BB]; memset(Hg,0,sizeof Hg);
    for(int t=0;t<nth;t++)for(int i=0;i<BB;i++)Hg[i]+=H[t*BB+i];
    int64_t tot=0; for(int i=0;i<BB;i++)tot+=Hg[i];

    /* survival Pr[B>=b] at integer b */
    printf("\n(a) excursion-height tail  Pr[B(n) >= b]   (B=log2(peak/n)):\n");
    printf("   b   Pr[B>=b]     ratio rho_b\n");
    double prevS=-1; double rho_acc=0; int rho_n=0;
    for(int b=1;b<=24;b++){
        int idx=2*b; int64_t cum=0; for(int i=idx;i<BB;i++)cum+=Hg[i];
        double S=(double)cum/tot; if(S<=0)break;
        double ratio = (prevS>0)? S/prevS : 0;
        printf("  %2d  %.4e   %s%.4f\n",b,S, prevS>0?"":"      ", ratio);
        if(prevS>0 && b>=4 && b<=18){rho_acc+=ratio;rho_n++;}
        prevS=S;
    }
    double rho = rho_n? rho_acc/rho_n : 0;
    printf("   -> geometric tail rate  rho ~ %.4f  (transient walk: rho<1)\n",rho);

    /* (b) BC exponent */
    double l2inv = log2(1.0/rho);
    double cstar = (l2inv>0)? 1.0/l2inv : INFINITY;
    printf("\n(b) Borel-Cantelli exponent:  Pr[B>=b] ~ rho^b, log2(1/rho) = %.4f\n",l2inv);
    printf("   sum_{n<=X} Pr[B(n) >= c log2 n] ~ sum n^{-c log2(1/rho)} converges iff c > c* = %.4f\n",cstar);
    printf("   (c*=1 <=> rho=1/2: above the peak~n^{2c} line, a.s. finitely many starts.\n");
    printf("    The marginal/critical line is exactly c=1, peak ~ n^2 -- consistent with N(n)~6*2^B.)\n");

    /* (c) discrete record/BC series sum_b Pr[B>=b] */
    double bcsum=0; for(int b=1;b<=40;b++){int idx=2*b; if(idx>=BB)break; int64_t cum=0; for(int i=idx;i<BB;i++)cum+=Hg[i]; bcsum+=(double)cum/tot;}
    printf("\n(c) discrete BC series  sum_b Pr[B>=b] = E[floor B] = %.4f  (finite <=> tail summable)\n",bcsum);
    printf("    Geometric tail => the per-orbit excursion height has finite mean and exponential\n");
    printf("    moments; the heavy tail is in N(n)=2^B (Pr[N>=x]~C/x), NOT in B itself.\n");
    free(H);
    return 0;
}
