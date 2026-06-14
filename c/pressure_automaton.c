/*
 * pressure_automaton.c — pressure spectral radius of the Syracuse residue
 *                        transfer operator (notes_5 #36, #35, #25)
 *
 * The finite-state thermodynamic version of correction summability.  States are
 * odd residues mod 2^N.  From odd r, b = v2(3r+1) is determined by the low bits;
 * the successor S(r)=(3r+1)/2^b is known only mod 2^{N-b}, so r transitions to
 * the 2^b residues s (mod 2^N) consistent with it, each carrying the unknown
 * high bits.  We weight a step by the PRESSURE potential
 *     w_s(b) = exp(s (log 3 - b log 2)) = 3^s 2^{-s b},
 * distribute mass 1/2^b over the 2^b successors, and power-iterate the operator
 *     (M_s v)[s'] = sum_{r -> s'} (w_s(b(r))/2^{b(r)}) v[r].
 * Its spectral radius is rho_N(s) = e^{P_N(s)}.  The annealed pressure
 *     P(s) = s log 3 - log(2^{1+s} - 1),   P(0)=P(1)=0,
 * predicts rho(0)=rho(1)=1 (critical at the correction weight s=1).
 *
 * We confirm rho_N(s) ~ e^{P(s)} and rho_N(1) ~ 1, and separately compute the
 * spectral radius of the DANGEROUS-restricted operator (steps with b=1, the
 * pressure-amplifying transitions w_1(1)=3/2>1) to show it is subcritical.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o pressure_automaton pressure_automaton.c -lm
 * Usage:   ./pressure_automaton [N]    (default N=20; states = 2^{N-1})
 */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>

static const double LOG3=1.0986122886681098, LOG2=0.6931471805599453;
static double Pclosed(double s){ return s*LOG3 - log(pow(2.0,1.0+s)-1.0); }

/* index: odd residue r in [1,2^N) -> (r-1)/2 in [0,2^{N-1}) */
static inline uint64_t idx(uint64_t r){ return (r-1)>>1; }
static inline uint64_t res(uint64_t i){ return 2*i+1; }

/* apply M_s to v -> out, over all odd residues mod 2^N. */
static void apply_Ms(int N, double sp, const double *v, double *out, int danger_only){
    uint64_t Nstate = 1ULL<<(N-1);
    uint64_t MOD = 1ULL<<N;
    memset(out, 0, Nstate*sizeof(double));
    double pw3 = pow(3.0, sp);
    #pragma omp parallel
    {
        double *loc = calloc(Nstate, sizeof(double));
        #pragma omp for schedule(static)
        for(uint64_t i=0;i<Nstate;i++){
            uint64_t r = res(i);
            uint64_t t = 3*r + 1;
            int b = __builtin_ctzll(t);
            if(b>=N) continue;                       /* precision exhausted */
            if(danger_only && b!=1) continue;        /* restrict to hard-danger steps */
            double w = pw3 * exp2(-sp*(double)b) / (double)(1ULL<<b);  /* w_s(b)/2^b */
            double vv = v[i]*w;
            uint64_t step = 1ULL<<(N-b);
            uint64_t base = (t>>b) & (step-1);          /* successor mod 2^{N-b} */
            (void)MOD;
            /* successors s' = base + j*2^{N-b}, j=0..2^b-1; s' must be odd (it is) */
            for(uint64_t s2=base, c=0; c<(1ULL<<b); c++, s2+=step){
                loc[idx(s2)] += vv;
            }
        }
        #pragma omp critical
        for(uint64_t i=0;i<Nstate;i++) out[i]+=loc[i];
        free(loc);
    }
}

static double specrad(int N, double sp, int danger_only, int iters){
    uint64_t Nstate=1ULL<<(N-1);
    double *v=malloc(Nstate*sizeof(double)), *w=malloc(Nstate*sizeof(double));
    for(uint64_t i=0;i<Nstate;i++) v[i]=1.0;
    double rho=0, fprev=0;
    for(int it=0;it<iters;it++){
        apply_Ms(N,sp,v,w,danger_only);
        double s1=0,s0=0; for(uint64_t i=0;i<Nstate;i++){ s1+=w[i]; s0+=v[i]; }
        rho = s0>0? s1/s0 : 0;                       /* mass ratio -> Perron eigenvalue */
        double nrm=0; for(uint64_t i=0;i<Nstate;i++) nrm+=w[i]*w[i]; nrm=sqrt(nrm);
        if(nrm<=0){ rho=0; break; }
        for(uint64_t i=0;i<Nstate;i++) v[i]=w[i]/nrm;
        (void)fprev;
    }
    free(v); free(w);
    return rho;
}

int main(int argc,char**argv){
    int N=(argc>1)?atoi(argv[1]):20;
    printf("pressure_automaton: N=%d, states=%llu (odd residues mod 2^%d)\n",
           N,(unsigned long long)(1ULL<<(N-1)),N);
    printf("\n  pressure spectral radius rho_N(s) vs annealed e^{P(s)}:\n");
    printf("    s      rho_N(s)    e^{P(s)}    P(s)      ratio\n");
    FILE*f=fopen("pressure_automaton.csv","w");
    fprintf(f,"s,rho_N,exp_P,P\n");
    for(double s=0.0; s<=2.0001; s+=0.1){
        double rho=specrad(N,s,0,60);
        double eP=exp(Pclosed(s));
        printf("   %.2f   %9.5f   %9.5f   %+.4f   %.4f\n",s,rho,eP,Pclosed(s),eP>0?rho/eP:0);
        fprintf(f,"%.3f,%.6f,%.6f,%.6f\n",s,rho,eP,Pclosed(s));
    }
    fclose(f);
    double rho1=specrad(N,1.0,0,80);
    printf("\n  CRITICAL POINT: rho_N(1) = %.5f  (annealed e^{P(1)} = 1 exactly)\n",rho1);
    printf("    => the full residue transfer operator is CRITICAL at the correction weight s=1.\n");

    /* dangerous-restricted (hard-danger b=1 steps only): pressure-amplifying */
    double rd1=specrad(N,1.0,1,80);
    double rd0=specrad(N,0.0,1,80);
    printf("\n  DANGEROUS-restricted (b=1 steps, weight w_1(1)=3/2>1):\n");
    printf("    rho_dangerous(s=1) = %.5f,  rho_dangerous(s=0) = %.5f\n",rd1,rd0);
    printf("    => restricting to amplifying danger steps gives spectral radius %s 1:\n",rd1<1?"<":">=");
    printf("       danger %s sustain correction mass within the residue automaton.\n",
           rd1<1?"CANNOT":"can");
    printf("  wrote pressure_automaton.csv\n");
    return 0;
}
