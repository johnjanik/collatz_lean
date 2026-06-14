/*
 * complexity.c — symbolic complexity of sub-equilibrium valuation words (pvt_10)
 *
 * BBEK (p-adic Littlewood) dichotomy: a counterexample word has SUBEXPONENTIAL
 * complexity (log p(n)/n -> 0, else equidistribution) and SUPER-Sturmian (else
 * Baker recurrence).  pvt_10: test which regime the Collatz sub-equilibrium
 * valuation words live in -- low (Baker/recurrence), high (positive entropy =>
 * equidistribution), or intermediate (new irreducible signature).
 *
 * We collect the valuation word b_i = v2(3x_i+1) along the maximal sub-equilibrium
 * ASCENTS of orbits n<=X, and measure (alphabet capped at A):
 *   - marginal entropy H0 = H(b), conditional H1=H(b'|b), H2=H(b'|b,b'') [entropy rate];
 *   - block complexity p(n) = #distinct length-n blocks over the ensemble, and
 *     the growth log p(n)/n (positive => exponential/high complexity).
 * Controls: Haar geometric (analytic H0=2 log2 ~1.386 nats, full entropy rate);
 *   the pvt_8 ascent-conditioned values are the data.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o complexity complexity.c -lm
 * Usage:   ./complexity [X]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
static const double L3=1.5849625007211561815;
#define UF 12.0
#define CC 2.0
#define A 8           /* alphabet: b in 1..A (cap) */
#define NMAX 6        /* block complexity up to length NMAX */

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("complexity: X=%llu threads=%d (sub-equilibrium ascents, alphabet b in 1..%d)\n",
        (unsigned long long)X,nth,A);
    /* joint counts for entropy: c0[b], c1[b][b'], c2[b][b'][b''] */
    int64_t *c0=calloc(A+1,8), (*c1)[A+1]=calloc((A+1)*(A+1),8);
    int64_t (*c2)[A+1][A+1]=calloc((A+1)*(A+1)*(A+1),8);
    /* block complexity: hash distinct length-n blocks. Use a set via sorted array per n -
       simpler: encode block as base-(A+1) integer, mark in a bitset for n<=4; for n=5,6 sample. */
    unsigned char *seen[NMAX+1]; long ssz[NMAX+1];
    for(int n=1;n<=NMAX;n++){ long s=1; for(int k=0;k<n;k++)s*=(A+1); ssz[n]=s; seen[n]=calloc(s,1); }

    #pragma omp parallel
    {
        int64_t *l0=calloc(A+1,8), (*l1)[A+1]=calloc((A+1)*(A+1),8);
        int64_t (*l2)[A+1][A+1]=calloc((A+1)*(A+1)*(A+1),8);
        static __thread int b[300000]; static __thread float u[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; u[0]=(float)log2((double)s);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=(float)(log2((double)s)-w);x=t;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<80)continue;
            int pk=bi; for(int t=bi;t<=bj;t++)if(u[t]>u[pk])pk=t;
            /* the ascent word b[bi..pk-1], cap symbols at A */
            for(int t=bi;t<pk;t++){
                int s0=b[t]>A?A:b[t]; l0[s0]++;
                if(t+1<pk){int s1=b[t+1]>A?A:b[t+1]; l1[s0][s1]++;
                    if(t+2<pk){int s2=b[t+2]>A?A:b[t+2]; l2[s0][s1][s2]++; } }
                /* block complexity: mark blocks of length n starting at t */
                for(int nn=1;nn<=NMAX && t+nn<=pk;nn++){ long code=0; int ok=1;
                    for(int k=0;k<nn;k++){int sk=b[t+k]>A?A:b[t+k]; code=code*(A+1)+sk;}
                    #pragma omp atomic write
                    seen[nn][code]=1; (void)ok; }
            }
        }
        #pragma omp critical
        { for(int i=0;i<=A;i++){c0[i]+=l0[i];for(int j=0;j<=A;j++){c1[i][j]+=l1[i][j];for(int k=0;k<=A;k++)c2[i][j][k]+=l2[i][j][k];}} }
        free(l0);free(l1);free(l2);
    }

    /* entropies (nats) */
    int64_t t0=0; for(int i=0;i<=A;i++)t0+=c0[i];
    double H0=0; for(int i=0;i<=A;i++)if(c0[i]){double p=(double)c0[i]/t0;H0-=p*log(p);}
    /* H1 = H(b'|b) = sum_b p(b) H(b'|b) */
    double H1=0; for(int i=0;i<=A;i++){int64_t ti=0;for(int j=0;j<=A;j++)ti+=c1[i][j]; if(!ti)continue; double pi=(double)ti/t0; double h=0;
        for(int j=0;j<=A;j++)if(c1[i][j]){double p=(double)c1[i][j]/ti;h-=p*log(p);} H1+=pi*h; }
    /* H2 = H(b''|b,b') */
    double H2=0; int64_t t2=0; for(int i=0;i<=A;i++)for(int j=0;j<=A;j++)for(int k=0;k<=A;k++)t2+=c2[i][j][k];
    for(int i=0;i<=A;i++)for(int j=0;j<=A;j++){int64_t tij=0;for(int k=0;k<=A;k++)tij+=c2[i][j][k]; if(!tij)continue; double pij=(double)tij/t2; double h=0;
        for(int k=0;k<=A;k++)if(c2[i][j][k]){double p=(double)c2[i][j][k]/tij;h-=p*log(p);} H2+=pij*h; }

    double Haar=2.0*log(2.0);   /* geometric entropy = E[j] log2 * ... = 2 ln2 */
    printf("\nentropy (nats):  H0(marginal)=%.4f  H1(b'|b)=%.4f  H2(b''|b,b')=%.4f\n",H0,H1,H2);
    printf("  Haar geometric H = 2 ln2 = %.4f\n",Haar);
    printf("  => entropy RATE estimate ~ H2 = %.4f nats (%.4f of Haar)\n",H2,H2/Haar);
    printf("  %s\n", H2 > 0.5 ? "POSITIVE entropy rate (HIGH complexity => BBEK Thm 2.1 analogue: equidistribution case)"
                              : H2 < 0.1 ? "near-ZERO entropy rate (LOW complexity => Baker/recurrence case)"
                              : "intermediate entropy rate");

    /* block complexity p(n) */
    printf("\nblock complexity p(n) (distinct length-n valuation blocks over ensemble):\n");
    printf("   n    p(n)      (A+1)^n     log p(n)/n\n");
    for(int n=1;n<=NMAX;n++){ long pn=0; for(long c=0;c<ssz[n];c++)if(seen[n][c])pn++;
        printf("  %2d  %8ld  %10ld   %.4f\n",n,pn,ssz[n],log((double)pn)/n); }
    printf("  log p(n)/n -> entropy rate (positive => exponential block growth = high complexity).\n");
    return 0;
}
