/*
 * block_exponent.c -- can variable-length blocks manufacture x3-entropy? (pvt_15)
 *
 * pvt_14 located the obstruction: the phase is x2-entropic, x3-deterministic (each step
 * adds exactly one ln3).  pvt_15 asks whether VARIABLE-LENGTH BLOCKS or a STOPPING-TIME
 * clock can convert the rank-one x2 entropy into genuine rank-two x2,x3 spreading.
 *
 * Block exponent cloud E = { (D_{m,L}, L) : 0<=m, 1<=L<=Lmax },  D_{m,L}=D_{m+L}-D_m.
 * Here the x2-exponent of a block is D_{m,L} and the x3-exponent is L.  The decisive
 * number is H(L | D_{m,L}) -- "manufactured x3-entropy."  But every renewal process has
 * H(L|D)>0 from sqrt-fluctuation; the real question is the RANK:
 *   - rank-one (renewal strip):  Var(L|D) ~ c*D (linear), cloud is a thin strip of slope
 *     = mean valuation, 2D-entropy RATE = 0.  Reclocking cannot create transverse entropy.
 *   - rank-two (genuine spreading): Var(L|D) super-linear, cloud fills 2D, positive rate.
 * We also dualize (Var(D|L)) and compare against a phase-randomized (shuffled-word)
 * control to isolate any sequential structure beyond the marginal.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o block_exponent block_exponent.c -lm
 * Usage:   ./block_exponent [X] [Lmax]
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
#define LMX 32
#define DMX 256

static inline uint64_t xs(uint64_t*s){uint64_t x=*s;x^=x<<13;x^=x>>7;x^=x<<17;*s=x;return x;}

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int Lmax=(argc>2)?atoi(argv[2]):LMX; if(Lmax>LMX)Lmax=LMX; if(Lmax<4)Lmax=4;
    int nth=omp_get_max_threads();
    printf("block_exponent: X=%llu Lmax=%d threads=%d (block cloud (D_{m,L},L) on sub-eq ascents)\n",
        (unsigned long long)X,Lmax,nth);
    /* joint counts cnt[L][D] (real) and shuf[L][D] (word-shuffled control) */
    int64_t (*cnt)[DMX]=calloc((Lmax+1)*DMX,8);
    int64_t (*shf)[DMX]=calloc((Lmax+1)*DMX,8);

    #pragma omp parallel
    {
        int64_t (*lc)[DMX]=calloc((Lmax+1)*DMX,8);
        int64_t (*ls)[DMX]=calloc((Lmax+1)*DMX,8);
        static __thread int b[300000],bs[300000]; static __thread double u[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; u[0]=log2((double)s);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=log2((double)s)-w;x=t;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<80)continue;
            int pk=bi; for(int t=bi;t<=bj;t++)if(u[t]>u[pk])pk=t;
            int len=pk-bi; if(len<Lmax+2)continue;
            /* shuffled copy of the ascent word (same marginal, sequential structure destroyed) */
            for(int i=0;i<len;i++)bs[i]=b[bi+i];
            uint64_t rng=0x9e3779b97f4a7c15ULL^(n*2654435761ULL);
            for(int i=len-1;i>0;i--){int j=(int)(xs(&rng)%(uint64_t)(i+1));int tmp=bs[i];bs[i]=bs[j];bs[j]=tmp;}
            /* prefix sums for fast block sums */
            for(int L=1;L<=Lmax;L++){
                for(int m=0;m+L<=len;m++){
                    int D=0; for(int k=0;k<L;k++)D+=b[bi+m+k]; if(D<DMX)lc[L][D]++;
                    int Ds=0; for(int k=0;k<L;k++)Ds+=bs[m+k]; if(Ds<DMX)ls[L][Ds]++;
                }
            }
        }
        #pragma omp critical
        { for(int L=0;L<=Lmax;L++)for(int D=0;D<DMX;D++){cnt[L][D]+=lc[L][D];shf[L][D]+=ls[L][D];} }
        free(lc);free(ls);
    }

    /* entropy helpers over the (L,D) ensemble (uniform over all (m,L) pairs) */
    for(int e=0;e<2;e++){ int64_t (*C)[DMX]=e?shf:cnt; const char*nm=e?"SHUFFLED ":"COLLATZ  ";
        int64_t tot=0; for(int L=1;L<=Lmax;L++)for(int D=0;D<DMX;D++)tot+=C[L][D];
        if(!tot)continue;
        /* marginals */
        int64_t mL[LMX+1]; memset(mL,0,sizeof mL); int64_t mD[DMX]; memset(mD,0,sizeof mD);
        for(int L=1;L<=Lmax;L++)for(int D=0;D<DMX;D++){mL[L]+=C[L][D];mD[D]+=C[L][D];}
        double HL=0,HD=0,HJ=0;
        for(int L=1;L<=Lmax;L++)if(mL[L]){double p=(double)mL[L]/tot;HL-=p*log2(p);}
        for(int D=0;D<DMX;D++)if(mD[D]){double p=(double)mD[D]/tot;HD-=p*log2(p);}
        for(int L=1;L<=Lmax;L++)for(int D=0;D<DMX;D++)if(C[L][D]){double p=(double)C[L][D]/tot;HJ-=p*log2(p);}
        printf("\n== %s block cloud ==\n",nm);
        printf("  H(L)=%.4f  H(D)=%.4f  H(L,D)=%.4f bits   H(L|D)=%.4f  H(D|L)=%.4f\n",
            HL,HD,HJ,HJ-HD,HJ-HL);
        printf("  mutual info I(L;D)=H(L)+H(D)-H(L,D)=%.4f bits (high => L,D tightly coupled = rank-one)\n",
            HL+HD-HJ);
        /* rank diagnosis: Var(L|D)/D across D -- constant => linear (renewal) => rank-one */
        printf("  rank diagnosis  D:   Var(L|D)   Var(L|D)/D   (constant ratio => renewal strip = RANK-ONE)\n");
        for(int D=10;D<=70;D+=10){ int64_t c=0; double sL=0,sL2=0;
            for(int L=1;L<=Lmax;L++)if(C[L][D]){c+=C[L][D];sL+=(double)L*C[L][D];sL2+=(double)L*L*C[L][D];}
            if(c<100)continue; double mu=sL/c, var=sL2/c-mu*mu;
            printf("                 %3d   %7.3f     %7.4f\n",D,var,var/D);
        }
    }
    printf("\n  Interpretation: I(L;D) near max & Var(L|D)/D ~ constant => the (x2,x3) exponents are\n");
    printf("  linearly slaved (thin strip of slope = mean valuation), 2D-entropy RATE = 0. The\n");
    printf("  block/clock trick yields only renewal sqrt-fluctuation, NOT genuine rank-two x3 entropy.\n");
    printf("  Equality of COLLATZ vs SHUFFLED H(L|D) => no sequential structure beyond the marginal.\n");
    free(cnt);free(shf);
    return 0;
}
