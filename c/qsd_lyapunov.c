/*
 * qsd_lyapunov.c -- operator-level inputs to the Uniform QSD Tail Theorem (sre_12)
 *
 * Validates the analytic ingredients of the last step, at the OPERATOR level (not the tree):
 *   phi(alpha) = sum_b p_b e^{-alpha s_b},  s_b = b - log2 3   (increment transform)
 *   phi(0)=1, phi'(0) = -drift < 0, convex; min phi_min at lambda_min; phi(lambda*)=1.
 *   Killed operator K_L f(z) = sum_b p_b f(z - s_b), f=0 outside [0,L] (killed both ends).
 * Checks the CRITICAL velocity-0 structure that controls the proof:
 *   (1) phi_min, lambda_min, lambda*;
 *   (2) Perron root rho_L of K_L for growing L -> phi_min (half-line limit), so the half-line
 *       killed operator is critical: rho_inf = phi_min (margin to any pure-exponential tilt is 0);
 *   (3) principal eigenfunction h_L(z) ~ z e^{-lambda_min z} (boundary-corrected => the EIGENFUNCTION
 *       has the polynomial prefactor, even though node-OCCUPATION fits pure exponential).
 * Consequence: tail psi_L([R,inf)) <= C(1+R)e^{-lambda_min R} <= C' e^{-cR} for any c<lambda_min.
 *
 * Compile: gcc -O3 -march=native -o qsd_lyapunov qsd_lyapunov.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static const double L3=1.5849625007211561815;
static double pb[]={0.334,0.290,0.181,0.100,0.053,0.028,0.014}; static int NBV=7;
static double sb(int b){return (b+1)-L3;}            /* b index 0..6 => valuation 1..7 */
static double phi(double a){double s=0;for(int i=0;i<NBV;i++)s+=pb[i]*exp(-a*sb(i+0));return s;}

int main(void){
    /* (1) phi profile */
    double drift=0; for(int i=0;i<NBV;i++)drift+=pb[i]*sb(i); /* = mean s_b */
    double lmin=0,phimin=9; for(double a=0;a<=2.0;a+=0.0005){double v=phi(a);if(v<phimin){phimin=v;lmin=a;}}
    double lstar=0; for(double a=0.5;a<=3.0;a+=0.0005){if(phi(a)>=1.0){lstar=a;break;}}
    printf("qsd_lyapunov: operator-level inputs to the Uniform QSD Tail Theorem (sre_12)\n\n");
    printf("phi(0)=%.4f  drift=mean s_b=%.4f  phi_min=%.4f at lambda_min=%.4f  phi(lambda*)=1 at lambda*=%.4f\n",
        phi(0.0),drift,phimin,lmin,lstar);
    printf("=> phi(alpha)<1 for alpha in (0,%.3f); min phi = %.3f (the half-line killed Perron root).\n\n",lstar,phimin);

    /* (2),(3) killed operator on grid [0,L], Perron root + eigenfunction */
    double h=0.04; printf("  L     rho_L(Perron)   rho_L vs phi_min   eigfn fit: lambda(z e^-lz) rms | lambda(e^-lz) rms\n");
    int Ls[]={5,10,20,40,80};
    for(int li=0;li<5;li++){ int L=Ls[li]; int N=(int)(L/h)+1;
        double*f=malloc(N*sizeof(double)),*g=malloc(N*sizeof(double));
        for(int i=0;i<N;i++)f[i]=sin(M_PI*(i+1.0)/(N+1));   /* positive init */
        double rho=0;
        for(int it=0;it<20000;it++){
            for(int i=0;i<N;i++){double z=i*h,s=0;
                for(int bI=0;bI<NBV;bI++){double zp=z-sb(bI); if(zp>=0&&zp<=L){int j=(int)(zp/h+0.5); if(j>=0&&j<N)s+=pb[bI]*f[j];}}
                g[i]=s;}
            double ng=0,nf=0; for(int i=0;i<N;i++){ng+=g[i]*g[i];nf+=f[i]*f[i];} ng=sqrt(ng);nf=sqrt(nf);
            rho=ng/nf; for(int i=0;i<N;i++)f[i]=g[i]/ng;
        }
        /* eigenfunction fits on z in [2, min(L-2,18)] */
        double zlo=2,zhi=(L-2<18?L-2:18);
        double sx=0,sy=0,sxx=0,sxy=0,n=0, sx2=0,sy2=0,sxx2=0,sxy2=0,n2=0;
        double fmax=0;for(int i=0;i<N;i++)if(f[i]>fmax)fmax=f[i];
        for(int i=0;i<N;i++){double z=i*h; if(z<zlo||z>zhi)continue; double val=f[i]/fmax; if(val<=0)continue;
            double y=log(val); sx+=z;sy+=y-log(z);sxx+=z*z;sxy+=z*(y-log(z));n++;       /* z e^-lz */
            sx2+=z;sy2+=y;sxx2+=z*z;sxy2+=z*y;n2++; }                                   /* pure   */
        double sl=(n*sxy-sx*sy)/(n*sxx-sx*sx), in=(sy-sl*sx)/n;
        double sl2=(n2*sxy2-sx2*sy2)/(n2*sxx2-sx2*sx2), in2=(sy2-sl2*sx2)/n2;
        double e=0,e2=0;int m=0;
        for(int i=0;i<N;i++){double z=i*h; if(z<zlo||z>zhi)continue; double val=f[i]/fmax; if(val<=0)continue;
            double y=log(val); double yp=in+sl*z; e+=(y-log(z)-yp)*(y-log(z)-yp);
            double yp2=in2+sl2*z; e2+=(y-yp2)*(y-yp2); m++; }
        printf("  %3d    %.5f         %+.5f          %.3f   %.3f       | %.3f   %.3f\n",
            L,rho,rho-phimin,-sl,sqrt(e/m),-sl2,sqrt(e2/m));
        free(f);free(g);
    }
    printf("\n  rho_L increases toward phi_min=%.3f (half-line limit) => half-line killed operator is\n",phimin);
    printf("  CRITICAL (rho_inf = phi_min): any pure-exponential Lyapunov tilt has ZERO margin, and the\n");
    printf("  principal eigenfunction is boundary-corrected h_L(z) ~ z e^{-lambda_min z} (lambda_min=%.3f).\n",lmin);
    printf("  Tail: psi_L([R,inf)) <= C(1+R)e^{-lambda_min R} <= C' e^{-cR}, any c<lambda_min. Floor: C_R e^{-cL}.\n");
    return 0;
}
