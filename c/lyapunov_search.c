/*
 * lyapunov_search.c — finite-state Lyapunov function G(x mod 2^r) (pvt_1 step 4)
 *
 * The annealed tail operator has spectral radius <= 0.9465 via F(h)=2^{-sh}.  A
 * pointwise proof would use a deterministic potential Phi(x,h)=2^{-sh} G(x mod 2^r).
 * We build the residue-resolved, correction-weighted, s-tilted transfer operator
 *   M_r[c -> c'] = avg over x in class c of  w(b(x)) * [S(x) in class c'],
 *   w(b) = 3*2^{-b} * 2^{-s(log2 3 - b)}   (correction weight x height tilt),
 * compute its Perron eigenvalue rho_r and right eigenvector G_r (the candidate
 * finite-state Lyapunov function), and check:
 *   - rho_r < 1  and stable as r grows (toward the annealed 0.9465);
 *   - G_r >= 0 and (M_r G_r)(c) = rho_r G_r(c)  (sub-eigenvector, exact at Perron);
 *   - whether G_r stabilizes / has simple structure.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o lyapunov_search lyapunov_search.c -lm
 * Usage:   ./lyapunov_search [r] [N]      (operator resolution r, enum depth N)
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static const double LOG2_3=1.5849625007211561815;
static const double SSTAR=0.562;

int main(int argc,char**argv){
    int r=(argc>1)?atoi(argv[1]):10;
    int N=(argc>2)?atoi(argv[2]):(r+8);
    int ST=1<<(r-1);                 /* odd residues mod 2^r */
    uint64_t TOPN=1ULL<<N;
    double s=SSTAR;
    /* weight per valuation b */
    double w[64]; for(int b=0;b<64;b++) w[b]=3.0*exp2(-(double)b)*exp2(-s*(LOG2_3-(double)b));
    printf("lyapunov_search: r=%d (states=%d), N=%d, s*=%.3f\n",r,ST,N,s);
    /* M[c][c'] dense */
    double *M=calloc((size_t)ST*ST,sizeof(double));
    int64_t *cnt=calloc(ST,sizeof(int64_t));
    uint64_t maskr=(1ULL<<r)-1;
    for(uint64_t x=1;x<TOPN;x+=2){
        unsigned __int128 t=3*(unsigned __int128)x+1; int b=0; while((t&1u)==0){t>>=1;b++;}
        uint64_t xp=(uint64_t)t;
        int c=(int)((x&maskr)>>1);          /* class of x mod 2^r (drop the fixed low bit) */
        int cp=(int)((xp&maskr)>>1);         /* class of S(x) */
        M[(size_t)c*ST+cp]+=w[b];
        cnt[c]++;
    }
    /* normalize rows by representative count -> transfer averages */
    for(int c=0;c<ST;c++){ if(cnt[c]==0)continue; double inv=1.0/(double)cnt[c];
        for(int cp=0;cp<ST;cp++) M[(size_t)c*ST+cp]*=inv; }
    /* power iteration for Perron right eigenvector G: (M G)(c)=rho G(c) */
    double *G=malloc(ST*sizeof(double)), *G2=malloc(ST*sizeof(double));
    for(int c=0;c<ST;c++)G[c]=1.0;
    double rho=0;
    for(int it=0;it<5000;it++){
        for(int c=0;c<ST;c++){ double sct=0; const double*row=&M[(size_t)c*ST]; for(int cp=0;cp<ST;cp++)sct+=row[cp]*G[cp]; G2[c]=sct; }
        double nrm=0; for(int c=0;c<ST;c++)nrm+=G2[c]*G2[c]; nrm=sqrt(nrm); if(nrm<1e-300)break;
        double num=0,den=0; for(int c=0;c<ST;c++){num+=G2[c]*G[c];den+=G[c]*G[c];}
        rho=num/den;
        for(int c=0;c<ST;c++)G[c]=G2[c]/nrm;
    }
    /* normalize G to max=1, report structure + sub-eigenvector residual */
    double gmax=0,gmin=1e18; for(int c=0;c<ST;c++){if(G[c]>gmax)gmax=G[c];if(G[c]<gmin&&cnt[c])gmin=G[c];}
    for(int c=0;c<ST;c++)G[c]/=gmax;
    /* check (M G)(c) <= rho G(c) residual */
    double maxres=0; for(int c=0;c<ST;c++){ if(!cnt[c])continue; double sct=0;const double*row=&M[(size_t)c*ST];for(int cp=0;cp<ST;cp++)sct+=row[cp]*G[cp]; double res=sct-rho*G[c]; if(fabs(res)>maxres)maxres=fabs(res); }
    printf("  Perron eigenvalue rho_r = %.6f   (annealed Lyapunov bound 0.9465)\n",rho);
    printf("  G_r range: [%.4f, 1.000]  (ratio gmax/gmin = %.3f)\n",gmin/gmax,gmax/gmin);
    printf("  sub-eigenvector residual max|M G - rho G| = %.2e  (0 = exact Perron Lyapunov)\n",maxres);
    printf("  => %s: rho_r %s 1 %s\n",
        rho<1?"SUBCRITICAL":"not subcritical", rho<1?"<":">=",
        rho<1?"(finite-state Lyapunov G_r exists; deterministic transfer is the open step)":"");
    /* print a few G values to inspect structure */
    printf("  G_r[c] for c=0..7 (residue (2c+1) mod 2^%d): ",r);
    for(int c=0;c<8&&c<ST;c++)printf("%.3f ",G[c]); printf("\n");
    free(M);free(cnt);free(G);free(G2);
    return 0;
}
