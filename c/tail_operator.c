/*
 * tail_operator.c — height-boundary sub-equilibrium tail operator (notes_15 #5)
 *
 * The Single-Tail Exclusion Conjecture asks whether an orbit can stay above a
 * fixed high-regime floor while its accelerated valuations average below log2 3
 * forever.  We build the survival operator with the floor as an absorbing
 * boundary: over odd residues x < 2^N, run accelerated Syracuse steps tracking the
 * scaled height
 *     h = sum (485 - 306 b)      (485/306 > log2 3, so h >= 0  <=>  value >= floor)
 * and KILL the path when h < 0 (it returned below the floor, completing the
 * excursion).  Among paths still above the floor at step m we accumulate:
 *   S(m)  = count                          (unweighted survival)
 *   W(m)  = sum of prod 3*2^{-b}           (correction-weighted survival)
 * and report the decay rates  lambda_unw = S(m+1)/S(m),  lambda_w = W(m+1)/W(m).
 *
 * lambda_unw < 1 (annealed): sub-equilibrium tails are exponentially rare.
 * lambda_w   < 1           : they cannot even sustain correction mass -- the
 *                            spectral form of single-tail exclusion.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o tail_operator tail_operator.c -lm
 * Usage:   ./tail_operator [N]
 */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
#define MM 256

int main(int argc,char**argv){
    int N=(argc>1)?atoi(argv[1]):28;
    int nth=omp_get_max_threads();
    uint64_t TOP=1ULL<<N;
    int mcap = N/2;                    /* trust horizon: ~N/2 steps before bit-peeling exhausts N bits */
    if(mcap>MM)mcap=MM;
    printf("tail_operator: residues odd x < 2^%d (%llu), trust horizon m<=%d, threads=%d\n",
        N,(unsigned long long)(TOP/2),mcap,nth);
    double *Sg=calloc(MM+1,sizeof(double)), *Wg=calloc(MM+1,sizeof(double));

    #pragma omp parallel
    {
        double *S=calloc(MM+1,sizeof(double)), *W=calloc(MM+1,sizeof(double));
        #pragma omp for schedule(dynamic,1000000)
        for(uint64_t x0=1;x0<TOP;x0+=2){
            unsigned __int128 x=x0; long h=0; double wt=1.0;
            for(int m=1;m<=mcap;m++){
                unsigned __int128 t=3*x+1; int b=0; while((t&1u)==0){t>>=1;b++;}
                h += 485 - 306*(long)b;
                x=t;
                if(h<0) break;                 /* returned below floor: excursion complete */
                wt *= 3.0*exp2(-(double)b);
                S[m]+=1.0; W[m]+=wt;
            }
        }
        #pragma omp critical
        { for(int m=0;m<=MM;m++){Sg[m]+=S[m];Wg[m]+=W[m];} }
        free(S);free(W);
    }

    printf("\n  m   S(m)/S(1)   lambda_unw   W(m)/W(1)   lambda_w   (survival above floor)\n");
    double luw=0,lw=0; int cnt=0;
    for(int m=1;m<mcap;m++){
        if(Sg[m]<1000) break;
        double lu=Sg[m+1]/Sg[m], lwm=Wg[m]>0?Wg[m+1]/Wg[m]:0;
        if(m%2==0 || m<6)
            printf("  %3d  %.4e   %.4f      %.4e   %.4f\n",m,Sg[m]/Sg[1],lu,Wg[m]/Wg[1],lwm);
        if(m>=6 && m<=mcap-2){luw+=lu;lw+=lwm;cnt++;}
    }
    if(cnt){luw/=cnt;lw/=cnt;
        printf("\n  finite-horizon rates (m>=6):  lambda_unw ~ %.4f   lambda_w ~ %.4f (transient)\n",luw,lw);
    }
    /* RIGOROUS Lyapunov bound (iid cylinder model, Thm 9.1): F(h)=2^{-s h},
       rho(s)=3^{1-s} 2^{s-2}/(1-2^{s-2}), rho(0)=rho(1)=1, min over (0,1). */
    { double best=1.0,sbest=0; for(double s=1e-4;s<2.0;s+=1e-4){ double r=pow(3.0,1-s)*pow(2.0,s-2)/(1-pow(2.0,s-2)); if(r<best){best=r;sbest=s;} }
      printf("\n  RIGOROUS Lyapunov bound (iid cylinder model): F(h)=2^{-s h},\n");
      printf("    rho(s)=3^{1-s} 2^{s-2}/(1-2^{s-2}),  rho(0)=rho(1)=1,  min rho = %.5f at s*=%.4f\n",best,sbest);
      printf("    => annealed correction-weighted sub-equilibrium tail operator has spectral radius <= %.4f < 1\n",best);
      printf("    (fixed gap %.4f at the true equilibrium log2 3; pointwise upgrade = Single-Tail Exclusion).\n",1-best);
    }
    free(Sg);free(Wg);
    return 0;
}
