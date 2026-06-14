/*
 * exit_scramble.c — post-exit 2-adic scrambling battery (notes_10)
 *
 * Central question: after a maximal hard (b=1) run of length d1 consumes d1+1 low
 * bits and forces an exit (v_exit>=2), is the NEXT hard run d2 at INDEPENDENT
 * (fresh) cost, or can it reuse the consumed budget?
 *
 * For odd x: d1 = leading count of v2(3x+1)=1 steps; v_exit = valuation of the
 * forced exit step; d2 = leading hard-run length of the post-exit odd state y.
 *
 *  #1  transition matrix  M(d1,d2)=Pr(d2|d1)
 *  #2  freshness          Q(d,d')=2^{d'} Pr(d2>=d'|d1=d)   (==1 <=> fresh/independent)
 *  #3/#6 exit law         Pr(v_exit=j|d1), mean             (shifted-geometric, mean 3?)
 *  #32 direct bit test    Pr(y == -1 mod 2^{r+1}) = Pr(d2>=r)  vs 2^{-r}
 *  #38 Haar vs height     residue enumeration (Haar) vs actual integers x<=Xh
 *
 * Haar mode: EXACT enumeration of odd x < 2^M, accepting samples that complete
 * within the M available bits (guard d1+v_exit+d2+5 < M); the free high bits
 * multiply uniformly, so accepted counts give the exact Haar law.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o exit_scramble exit_scramble.c -lm
 * Usage:   ./exit_scramble [M] [Xheight]
 */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
#define DM 16     /* cap on d1,d2 */
#define VM 28     /* cap on v_exit */

typedef struct {
    int64_t H[DM+1][DM+1];      /* H[d1][d2] */
    int64_t Vx[DM+1][VM+1];     /* Vx[d1][v_exit] */
    int64_t row[DM+1];          /* count per d1 (accepted) */
} acc_t;

/* measure (d1, v_exit, d2) for odd x; return bits consumed (approx) or -1 if x even */
static inline int measure(uint64_t x0, int *pd1, int *pvx, int *pd2){
    unsigned __int128 x = x0;
    int d1=0;
    while(1){ unsigned __int128 t=3*x+1; int b=0; unsigned __int128 tt=t; while((tt&1u)==0){tt>>=1;b++;}
        if(b==1){ x=tt; d1++; } else { /* exit */ *pvx=b; x=tt; break; } }
    int vx=*pvx;
    /* now x = post-exit odd state y; measure its leading hard run d2 */
    int d2=0;
    { unsigned __int128 y=x;
      while(1){ unsigned __int128 t=3*y+1; int b=0; unsigned __int128 tt=t; while((tt&1u)==0){tt>>=1;b++;}
        if(b==1){ y=tt; d2++; if(d2>=DM) break; } else break; } }
    *pd1=d1; *pd2=d2;
    return d1 + vx + d2 + 5;   /* approx bits consumed */
}

int main(int argc,char**argv){
    int M = (argc>1)?atoi(argv[1]):30;
    uint64_t Xh = (argc>2)?strtoull(argv[2],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    uint64_t TOP = 1ULL<<M;
    printf("exit_scramble: Haar enumeration odd x < 2^%d (%llu odds), height x<=%llu, threads=%d\n",
        M,(unsigned long long)(TOP/2),(unsigned long long)Xh,nth);

    /* ---------- Haar: exact residue enumeration ---------- */
    acc_t *A=calloc(nth,sizeof(acc_t));
    #pragma omp parallel
    {
        acc_t *a=&A[omp_get_thread_num()];
        #pragma omp for schedule(dynamic,1000000)
        for(uint64_t x=1; x<TOP; x+=2){
            int d1,vx,d2; int bits=measure(x,&d1,&vx,&d2);
            if(bits >= M) continue;                  /* would read absent high bits */
            if(d1>DM)d1=DM; if(d2>DM)d2=DM; if(vx>VM)vx=VM;
            a->H[d1][d2]++; a->Vx[d1][vx]++; a->row[d1]++;
        }
    }
    acc_t g; memset(&g,0,sizeof g);
    for(int t=0;t<nth;t++){ for(int i=0;i<=DM;i++){ g.row[i]+=A[t].row[i];
        for(int j=0;j<=DM;j++)g.H[i][j]+=A[t].H[i][j];
        for(int j=0;j<=VM;j++)g.Vx[i][j]+=A[t].Vx[i][j]; } }

    printf("\n#1 transition matrix M(d1,d2)=Pr(d2|d1)   [Haar; geometric baseline Pr(d2=j)=2^-(j+1)]\n");
    printf("  d1\\d2  ");
    for(int d2=0;d2<=8;d2++)printf("  %5d",d2);
    printf("    (n=accepted)\n");
    for(int d1=1;d1<=10;d1++){ if(g.row[d1]<10000)continue;
        printf("  %4d   ",d1);
        for(int d2=0;d2<=8;d2++)printf(" %.4f",(double)g.H[d1][d2]/g.row[d1]);
        printf("   %lld\n",(long long)g.row[d1]);
    }
    printf("  geom   ");
    for(int d2=0;d2<=8;d2++)printf(" %.4f",exp2(-(double)(d2+1)));
    printf("\n");

    printf("\n#2 freshness Q(d,d')=2^{d'} Pr(d2>=d'|d1=d)   [==1 <=> fresh/independent]\n");
    printf("  d1\\d'  ");
    for(int dp=1;dp<=8;dp++)printf("  %5d",dp);
    printf("\n");
    for(int d1=1;d1<=10;d1++){ if(g.row[d1]<10000)continue;
        printf("  %4d   ",d1);
        for(int dp=1;dp<=8;dp++){ int64_t s=0; for(int j=dp;j<=DM;j++)s+=g.H[d1][j];
            double P=(double)s/g.row[d1]; printf(" %.4f",P*exp2((double)dp)); }
        printf("\n");
    }

    printf("\n#3/#6 exit valuation Pr(v_exit=j|d1) and mean   [shifted-geom on {2,3,..}, mean 3?]\n");
    printf("  d1    P(v=2) P(v=3) P(v=4) P(v>=5)   E[v_exit]\n");
    for(int d1=1;d1<=8;d1++){ if(g.row[d1]<10000)continue;
        int64_t tot=0; double e=0; for(int j=0;j<=VM;j++){tot+=g.Vx[d1][j]; e+=(double)j*g.Vx[d1][j];}
        if(tot<1)continue; e/=tot;
        int64_t v5=0; for(int j=5;j<=VM;j++)v5+=g.Vx[d1][j];
        printf("  %3d   %.4f %.4f %.4f %.4f   %.4f\n",d1,
            (double)g.Vx[d1][2]/tot,(double)g.Vx[d1][3]/tot,(double)g.Vx[d1][4]/tot,(double)v5/tot,e);
    }

    /* weighted repeated-hard-run chain: K[d][d']=Pr(d2=d'|d1)*(3/2)^{d'}*E[3*2^-v_exit]
       power-iterate for spectral radius (the correction-weighted transfer operator). */
    {
        double K[DM+1][DM+1]; double exitw[DM+1];
        for(int d1=0;d1<=DM;d1++){ int64_t tot=0; double ew=0;
            for(int j=0;j<=VM;j++){tot+=g.Vx[d1][j]; ew += g.Vx[d1][j]*3.0*exp2(-(double)j);}
            exitw[d1]= tot? ew/tot : 0; }
        for(int d=0;d<=DM;d++)for(int dp=0;dp<=DM;dp++){
            double p = g.row[d]? (double)g.H[d][dp]/g.row[d] : 0;
            K[d][dp] = p * exp2((double)dp*log2(1.5)) * exitw[d]; }
        double v[DM+1]; for(int i=0;i<=DM;i++)v[i]=1.0; double lam=0;
        for(int it=0;it<2000;it++){ double w[DM+1]; double nrm=0;
            for(int dp=0;dp<=DM;dp++){ double s=0; for(int d=0;d<=DM;d++)s+=v[d]*K[d][dp]; w[dp]=s; nrm+=s*s; }
            nrm=sqrt(nrm); if(nrm<1e-300)break; lam=0; for(int i=0;i<=DM;i++){w[i]/=nrm; }
            /* Rayleigh-ish: lam from ratio */
            double num=0,den=0; for(int dp=0;dp<=DM;dp++){ double s=0; for(int d=0;d<=DM;d++)s+=w[d]*K[d][dp]; num+=s*w[dp]; den+=w[dp]*w[dp]; }
            lam = den>0? num/den:0; for(int i=0;i<=DM;i++)v[i]=w[i]; }
        printf("\n#8 correction-weighted repeated-run chain  K[d][d']=Pr(d2=d'|d1)*(3/2)^{d'}*E[3*2^-v_exit]\n");
        printf("   spectral radius rho(K) = %.4f   [<1 => repeated hard runs subcritical w/ correction wt]\n",lam);
        printf("   (mean exit weight E[3*2^-v_exit] over d1: %.4f; per-step b=1 amplification 3/2.)\n",exitw[2]);
    }

    /* ---------- height-ordered: actual integers x<=Xh ---------- */
    acc_t *B=calloc(nth,sizeof(acc_t));
    #pragma omp parallel
    {
        acc_t *a=&B[omp_get_thread_num()];
        #pragma omp for schedule(dynamic,1000000)
        for(uint64_t x=1; x<=Xh; x+=2){
            int d1,vx,d2; measure(x,&d1,&vx,&d2);
            if(d1>DM)d1=DM; if(d2>DM)d2=DM; if(vx>VM)vx=VM;
            a->H[d1][d2]++; a->Vx[d1][vx]++; a->row[d1]++;
        }
    }
    acc_t gb; memset(&gb,0,sizeof gb);
    for(int t=0;t<nth;t++)for(int i=0;i<=DM;i++){gb.row[i]+=B[t].row[i];for(int j=0;j<=DM;j++)gb.H[i][j]+=B[t].H[i][j];}
    printf("\n#38 Haar vs height-ordered: Q(d,d')=2^{d'}Pr(d2>=d'|d1=d), height x<=%llu\n",(unsigned long long)Xh);
    printf("  d1\\d'  ");
    for(int dp=1;dp<=6;dp++)printf("  %5d",dp);
    printf("\n");
    for(int d1=1;d1<=8;d1++){ if(gb.row[d1]<10000)continue;
        printf("  %4d   ",d1);
        for(int dp=1;dp<=6;dp++){ int64_t s=0; for(int j=dp;j<=DM;j++)s+=gb.H[d1][j];
            printf(" %.4f",(double)s/gb.row[d1]*exp2((double)dp)); }
        printf("\n");
    }
    printf("  (Haar Q~1 => exact independence; height Q close to Haar => no height obstruction at\n");
    printf("   the pure hard-run level; deviations would localize the gap.)\n");
    free(A);free(B);
    return 0;
}
