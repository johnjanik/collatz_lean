/*
 * spine_gap.c -- DECISIVE killed-spine spectral-scale test (dd_critique6 task 2).
 *
 * dd_critique6: the depth bound depth<=KL is NOT a bounded-variance consequence. Classical CENTERED
 * strip survival is L^2, but the numerics measured depth ~ K L (LINEAR). RED FLAG. Settle it by
 * computing the killed-spine operator's spectral gap 1-rho_L^spine as a function of L:
 *   1 - rho_L ~ 1/L   => depth scale L   (linear; what the data suggested)
 *   1 - rho_L ~ 1/L^2 => depth scale L^2 (diffusive; theory for centered walks)
 *
 * Two operators on the deficit strip delta in [0,L], discretized at bin width h, Dirichlet-killed
 * outside [0,L]:
 *  (A) RAW many-to-one  : increments s_b = b - log2 3 with the offspring law mu_b (mean offspring 1,
 *      DRIFT phi'(0) = sum mu_b s_b = +0.805 > 0). Expect O(1) gap (drift-killed bulk; Route C).
 *  (B) VELOCITY-0 spine : the lambda_min-tilt nu_b = mu_b e^{-lambda_min s_b}/phi(lambda_min) with
 *      lambda_min solving sum mu_b s_b e^{-lambda s_b}=0 (ZERO tilted drift => CENTERED walk). This
 *      is the deepest-lineage / frontier spine. Expect 1-rho_L ~ 1/L^2 if diffusive.
 *
 * For each operator and L in {5,10,20,40,80,160}, power-iterate the top eigenvalue rho_L, then test
 * (1-rho_L)*L and (1-rho_L)*L^2 for constancy. Constant (1-rho)L => scale L; constant (1-rho)L^2 =>
 * scale L^2. This is the decisive diagnostic the critique demands before R3 is written.
 *
 * Offspring law mu_b (b=1..7) from deficit_rank.c (per-child b-distribution, sum=1, mean b=2.39):
 *   0.334, 0.290, 0.181, 0.100, 0.053, 0.028, 0.014
 * Compile: gcc -O3 -march=native -o spine_gap spine_gap.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static const double L3=1.5849625007211562;
static const double mu[8]={0,0.334,0.290,0.181,0.100,0.053,0.028,0.014}; /* mu[b], b=1..7 */

/* tilted offspring sum phi(lambda)=sum mu_b e^{-lambda s_b}; and drift numerator sum mu_b s_b e^{-l s_b} */
static double phi(double lam){double s=0;for(int b=1;b<=7;b++){double sb=b-L3;s+=mu[b]*exp(-lam*sb);}return s;}
static double driftnum(double lam){double s=0;for(int b=1;b<=7;b++){double sb=b-L3;s+=mu[b]*sb*exp(-lam*sb);}return s;}

/* top eigenvalue of the killed strip operator with increment weights w_b at increments s_b,
   discretized at bin width h on [0,L]. (T f)(x) = sum_b w_b f(x+s_b) 1_{x+s_b in [0,L]}. */
static double rho_strip(double L,double h,const double*w){
    int n=(int)(L/h)+1; if(n<4)n=4;
    double *f=malloc(n*sizeof(double)),*g=malloc(n*sizeof(double));
    for(int i=0;i<n;i++)f[i]=1.0;
    double rho=0;
    for(int it=0;it<20000;it++){
        for(int i=0;i<n;i++)g[i]=0;
        for(int i=0;i<n;i++){ double x=i*h; if(f[i]==0)continue;
            for(int b=1;b<=7;b++){ double y=x+(b-L3); if(y<0||y>L)continue; /* Dirichlet kill outside */
                int j=(int)(y/h+0.5); if(j<0||j>=n)continue; g[j]+=w[b]*f[i]; } }
        double ng=0,nf=0; for(int i=0;i<n;i++){ng+=g[i]*g[i];nf+=f[i]*f[i];}
        ng=sqrt(ng);nf=sqrt(nf); rho=ng/(nf>0?nf:1);
        if(ng>0)for(int i=0;i<n;i++)f[i]=g[i]/ng;
        if(it>200&&it%200==0){ /* convergence check */ }
    }
    free(f);free(g); return rho;
}

int main(void){
    double drift0=driftnum(0.0); double mean_off=phi(0.0);
    printf("spine_gap: killed-spine spectral-scale test (dd_critique6 task 2)\n");
    printf("offspring law mu_b: sum=%.4f (mean offspring), raw drift phi'(0)=sum mu_b s_b=%.4f\n\n",mean_off,drift0);
    /* find lambda_min: driftnum(lambda)=0 (zero tilted drift => centered spine) */
    double lo=0,hi=5,lam;
    for(int it=0;it<200;it++){lam=(lo+hi)/2; double d=driftnum(lam); if(d>0)lo=lam;else hi=lam;}
    double lammin=lam, phimin=phi(lammin);
    printf("velocity-0 tilt: lambda_min=%.4f, phi(lambda_min)=%.4f (tilted drift=%.2e)\n\n",
        lammin,phimin,driftnum(lammin));
    /* operator weights */
    double wRAW[8],wSPN[8];
    for(int b=1;b<=7;b++){ double sb=b-L3; wRAW[b]=mu[b]; wSPN[b]=mu[b]*exp(-lammin*sb)/phimin; }
    /* tilted spine law normalized stochastic: sum wSPN = 1 (no killing => rho=1) */
    double sumspn=0; for(int b=1;b<=7;b++)sumspn+=wSPN[b];
    printf("spine law (velocity-0) sum=%.4f, mean increment=%.4f (should be ~0)\n",
        sumspn, ({double m=0;for(int b=1;b<=7;b++)m+=wSPN[b]*(b-L3);m;}));
    /* spine b-law for reference */
    printf("spine q_b (b=1..7): "); for(int b=1;b<=7;b++)printf("%.3f ",wSPN[b]); printf("\n\n");

    double h=0.02;
    int Ls[]={5,10,20,40,80,160}; int nL=6;
    printf("=== (B) VELOCITY-0 SPINE (centered, normalized stochastic) ===\n");
    printf("  L     rho_L      1-rho_L      (1-rho)*L     (1-rho)*L^2\n");
    for(int i=0;i<nL;i++){double L=Ls[i]; double r=rho_strip(L,h,wSPN); double g=1-r;
        printf("  %-4d  %.6f   %.3e    %.4f       %.4f\n",Ls[i],r,g,g*L,g*L*L);}
    printf("\n=== (A) RAW MANY-TO-ONE (drift +0.805, not normalized; rho is E Z growth) ===\n");
    printf("  L     rho_L      1-rho_L      (1-rho)*L     (1-rho)*L^2\n");
    for(int i=0;i<nL;i++){double L=Ls[i]; double r=rho_strip(L,h,wRAW); double g=1-r;
        printf("  %-4d  %.6f   %.3e    %.4f       %.4f\n",Ls[i],r,g,g*L,g*L*L);}
    printf("\nDIAGNOSIS: if (1-rho)*L is CONSTANT across L => depth scale ~ L (linear).\n");
    printf("           if (1-rho)*L^2 is CONSTANT => depth scale ~ L^2 (diffusive). DECISIVE for R3.\n");
    return 0;
}
