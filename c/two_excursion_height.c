/*
 * two_excursion_height.c — minimal height for one vs two critical excursions (notes_10 #11)
 *
 * The post-exit 2-adic budget resets freely for HARD RUNS (exit_scramble.c), so
 * the residual gap is whether a second FULL critical excursion costs fresh
 * MULTIPLICATIVE HEIGHT.  Decompose each orbit into excursions above the running
 * minimum (high-regime floor v >= 2^UFLOOR); an excursion is A-critical iff
 * peak >= v^2 / 2^A, i.e. critical for all A >= amin := v - h (h = peak-floor).
 * For each slack A and r in {1,2}, find
 *     x_min^(r)(A) = min start realizing r A-critical excursions,
 * via the two smallest amin per orbit (best1 <= best2).  The diagnostic is
 *     R(A) = log2 x_min^(2)(A) / log2 x_min^(1)(A).
 * R(A) ~ 1 => two excursions chain at no extra height (cheap).
 * R(A) >> 1 (or x_min^(2) absent) => a second critical excursion costs fresh
 * height -- the height-conditioned non-chaining mechanism.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o two_excursion_height two_excursion_height.c -lm
 * Usage:   ./two_excursion_height [X]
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
#define UFLOOR 12.0
#define AMAX 16.0
#define STEP 0.25
#define NB ((int)(AMAX/STEP)+1)    /* bins of A in [0,AMAX] */

static inline int abin(double a){ if(a<0)a=0; int b=(int)(a/STEP); if(b<0)b=0; if(b>=NB)b=NB-1; return b; }

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    int nth=omp_get_max_threads();
    printf("two_excursion_height: X=%llu threads=%d UFLOOR=2^%.0f\n",(unsigned long long)X,nth,UFLOOR);
    uint64_t (*bm1)[NB]=malloc(nth*sizeof(*bm1));   /* per-thread: min n with best1 in bin b */
    uint64_t (*bm2)[NB]=malloc(nth*sizeof(*bm2));
    for(int t=0;t<nth;t++)for(int b=0;b<NB;b++){bm1[t][b]=UINT64_MAX;bm2[t][b]=UINT64_MAX;}

    #pragma omp parallel
    {
        int tid=omp_get_thread_num();
        static __thread float uu[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1;
            unsigned __int128 seed=x; int K=0; double w=0; uu[0]=(float)log2((double)seed);
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}w+=(double)b-LOG2_3;uu[K+1]=(float)(log2((double)seed)-w);x=t;K++;}
            /* two smallest amin among high-regime running-min excursions */
            double b1=1e18,b2=1e18; double runmin=uu[0],curmax=uu[0]; int open=0;
            for(int t=1;t<=K;t++){
                if(uu[t]<=runmin){ if(open){ double v=runmin,h=curmax-runmin;
                        if(v>=UFLOOR){ double amin=v-h; if(amin<b1){b2=b1;b1=amin;} else if(amin<b2)b2=amin; }
                        open=0; }
                    runmin=uu[t];curmax=uu[t];
                } else { open=1; if(uu[t]>curmax)curmax=uu[t]; }
            }
            if(open){ double v=runmin,h=curmax-runmin; if(v>=UFLOOR){ double amin=v-h;
                if(amin<b1){b2=b1;b1=amin;} else if(amin<b2)b2=amin; } }
            if(b1<=AMAX){ int b=abin(b1); if(n<bm1[tid][b])bm1[tid][b]=n; }
            if(b2<=AMAX){ int b=abin(b2); if(n<bm2[tid][b])bm2[tid][b]=n; }
        }
    }
    /* merge */
    uint64_t M1[NB],M2[NB]; for(int b=0;b<NB;b++){M1[b]=UINT64_MAX;M2[b]=UINT64_MAX;}
    for(int t=0;t<nth;t++)for(int b=0;b<NB;b++){ if(bm1[t][b]<M1[b])M1[b]=bm1[t][b]; if(bm2[t][b]<M2[b])M2[b]=bm2[t][b]; }
    /* prefix-min: x_min^(r)(A_a) = min over bins b<=a */
    uint64_t P1[NB],P2[NB]; uint64_t c1=UINT64_MAX,c2=UINT64_MAX;
    for(int b=0;b<NB;b++){ if(M1[b]<c1)c1=M1[b]; P1[b]=c1; if(M2[b]<c2)c2=M2[b]; P2[b]=c2; }

    printf("\n    A     x_min^(1)(A)   log2x1     x_min^(2)(A)     log2x2     R=log2x2/log2x1\n");
    for(int b=0;b<NB;b++){ double A=b*STEP;
        int nearthr = (A>=5.0 && A<=8.0);                  /* full 0.25 resolution near A_c */
        if(!nearthr && fmod(A,0.5)>1e-9 && A>1.0) continue;
        uint64_t x1=P1[b], x2=P2[b];
        double l1=(x1==UINT64_MAX)?0.0:log2((double)x1);
        double l2=(x2==UINT64_MAX)?0.0:log2((double)x2);
        char c1[24],c2[24],cl2[16],cr[16];
        if(x1==UINT64_MAX) snprintf(c1,sizeof c1,"(none)"); else snprintf(c1,sizeof c1,"%llu",(unsigned long long)x1);
        if(x2==UINT64_MAX){ snprintf(c2,sizeof c2,"(none<=X)"); snprintf(cl2,sizeof cl2,"  --"); snprintf(cr,sizeof cr,"  --"); }
        else { snprintf(c2,sizeof c2,"%llu",(unsigned long long)x2); snprintf(cl2,sizeof cl2,"%.3f",l2);
               snprintf(cr,sizeof cr,(x1==UINT64_MAX)?"--":"%.4f",l2/(l1>0?l1:1)); }
        printf("  %5.2f  %14s  %7.3f   %14s  %8s   %s\n",A,c1,l1,c2,cl2,cr);
    }
    printf("\n   first A with x_min^(2) found (chaining): ");
    {int found=0; for(int b=0;b<NB;b++) if(P2[b]!=UINT64_MAX){ printf("A=%.2f  x_min^(2)=%llu (log2=%.2f)\n",b*STEP,(unsigned long long)P2[b],log2((double)P2[b])); found=1; break; } if(!found)printf("none <= X\n");}
    printf("   (R(A)~1 => two critical excursions chain cheaply; R(A) large or x_min^(2) absent\n");
    printf("    for small A => second critical excursion costs FRESH multiplicative height.)\n");
    free(bm1);free(bm2);
    return 0;
}
