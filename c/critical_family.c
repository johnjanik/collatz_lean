/*
 * critical_family.c — critical lift-family structure (notes_8)
 *
 * notes_7 showed the n^2 line is crossed (B(n)=log2(peak/n) >= log2 n at k>=28),
 * with witnesses forming a thin family around the record seed 319804831.  notes_8
 * asks for the *arithmetic organization* of those witnesses and, decisively,
 * whether a single forward orbit can CHAIN critical excursions.  Tests:
 *
 *  (A) Witness genealogy by forward merge.  Collect all n with B(n) >= log2 n - A
 *      (A=0..3).  Two witnesses whose orbits reach the SAME peak value a_max are
 *      the same forward family.  Report #distinct peaks (seeds) per dyadic shell:
 *      is it bounded?  Report family sizes and the top families' members + ratios.
 *
 *  (B) Family recurrence (THE test).  Decompose each orbit's value profile
 *      u_t=log2(a_t) into trough->peak->trough excursions.  An excursion from a
 *      local trough value v is "locally critical at level A" if it rises to
 *      >= v^2 / 2^A  (i.e. u_peak - u_trough >= u_trough - A).  Count locally
 *      critical excursions PER ORBIT.  If essentially every orbit has at most one,
 *      critical families do NOT chain -> the pointwise theorem's mechanism.
 *
 *  (C) Seed cylinder.  For the deepest witness, print the excursion valuation word
 *      and the residue n mod 2^(D+1) (the cylinder of the critical block).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o critical_family critical_family.c -lm
 * Usage:   ./critical_family [X]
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
#define SHELLS 48
#define WCAP 400000
#define RA 3          /* collect witnesses with B >= log2 n - RA */
#define NREC 6        /* locally-critical levels A=0..5 -> index */

typedef struct { uint64_t n; unsigned __int128 amax; float B; int m, maxrun, D; } wit_t;

typedef struct {
    wit_t *W; int nw, wover;
    int64_t rechist[NREC][16];           /* [A][#locally-critical excursions per orbit] */
    int recmax[NREC];
} acc_t;

int cmp_amax(const void*a,const void*b){ const wit_t*x=a,*y=b;
    if(x->amax<y->amax)return -1; if(x->amax>y->amax)return 1;
    return (x->n<y->n)?-1:(x->n>y->n); }

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    int nth=omp_get_max_threads();
    printf("critical_family: X=%llu threads=%d\n",(unsigned long long)X,nth);
    acc_t *A=calloc(nth,sizeof(acc_t));
    for(int t=0;t<nth;t++) A[t].W=malloc(sizeof(wit_t)*WCAP);

    #pragma omp parallel
    {
        acc_t *a=&A[omp_get_thread_num()];
        static __thread int bb[300000];
        static __thread float uu[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; int K=0;
            while((x&1u)==0)x>>=1;
            unsigned __int128 seed=x;
            /* track values: u_t = log2(a_t); a_t are the ODD iterates.  Also peak. */
            double w=0,mn=0; int tstar=0; uu[0]=(float)log2((double)seed);
            unsigned __int128 v=seed, amax=seed; int Dstar=0,Dacc=0;
            while(x!=1&&K<300000){
                unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}bb[K]=b;x=t;
                w+=(double)b-LOG2_3; Dacc+=b;
                if(w<mn){mn=w;tstar=K+1;Dstar=Dacc;}
                uu[K+1]=(float)(log2((double)seed)-w);
                K++;
            }
            double B=-mn;
            double l2n=log2((double)seed);
            /* peak value a_max = seed * 2^B (use exact via recompute at tstar) */
            /* recompute amax exactly by replaying to tstar */
            {unsigned __int128 y=seed; for(int j=0;j<tstar;j++){unsigned __int128 t=3*y+1;int b=bb[j];y=t>>b;} amax=y;}
            int k=0;{uint64_t q=(uint64_t)(seed>>0);}  /* shell from n */
            {uint64_t q=n; k=0; while(q>>=1)k++; if(k>=SHELLS)k=SHELLS-1;}
            /* (A) witness */
            if(n>=256 && B>=l2n-RA){
                if(a->nw<WCAP){ int run=0,mx=0; for(int j=0;j<tstar;j++){if(bb[j]==1){run++;if(run>mx)mx=run;}else run=0;}
                    wit_t*ww=&a->W[a->nw++]; ww->n=n; ww->amax=amax; ww->B=(float)B; ww->m=tstar; ww->maxrun=mx; ww->D=Dstar; }
                else a->wover++;
            }
            /* (B) family recurrence: decompose the path into excursions ABOVE the
               RUNNING MINIMUM (not adjacent local extrema -- the big B(n) excursion
               is a sum of local wiggles).  From each running-min floor v (record
               low value), the orbit mounts to some max before returning to <= v; the
               excursion height is (max - v).  It is locally critical at level A if
               height >= v - A (i.e. peak >= v^2/2^A), counted only for v >= UFLOOR
               (high regime, excluding the small-value absorbing tail).  Chaining =
               two such excursions from successively lower floors in one orbit. */
            #define UFLOOR 12.0
            for(int ai=0;ai<NREC;ai++){
                int cnt=0; double runmin=uu[0], curmax=uu[0]; int open=0;
                for(int t=1;t<=K;t++){
                    if(uu[t]<=runmin){
                        if(open){ double h=curmax-runmin; if(runmin>=UFLOOR && h>=runmin-ai) cnt++; open=0; }
                        runmin=uu[t]; curmax=uu[t];
                    } else { open=1; if(uu[t]>curmax)curmax=uu[t]; }
                }
                if(open){ double h=curmax-runmin; if(runmin>=UFLOOR && h>=runmin-ai) cnt++; }
                if(cnt>15)cnt=15; a->rechist[ai][cnt]++; if(cnt>a->recmax[ai])a->recmax[ai]=cnt;
            }
            (void)l2n;(void)v;
        }
    }

    /* ---- merge witnesses ---- */
    int totw=0,totover=0; for(int t=0;t<nth;t++){totw+=A[t].nw;totover+=A[t].wover;}
    wit_t *all=malloc(sizeof(wit_t)*(size_t)(totw+1)); int na=0;
    for(int t=0;t<nth;t++)for(int i=0;i<A[t].nw;i++)all[na++]=A[t].W[i];
    qsort(all,na,sizeof(wit_t),cmp_amax);

    /* witness counts by A-threshold (B >= log2 n - A) */
    printf("\n(A) critical witnesses (n>=256, B>=log2 n - %d): %d collected (+%d overflow)\n",RA,totw,totover);
    for(int aa=0;aa<=RA;aa++){ int c=0; for(int i=0;i<na;i++){double l2=log2((double)all[i].n); if(all[i].B>=l2-aa)c++;}
        printf("   #{B >= log2 n - %d} = %d\n",aa,c); }

    /* cluster by amax (forward merge) */
    int nfam=0; int64_t famsz_sum=0; int famsz_max=0;
    /* count distinct amax, and distinct amax per dyadic shell of the family's min n */
    int shell_seeds[SHELLS]; memset(shell_seeds,0,sizeof shell_seeds);
    for(int i=0;i<na;){ int j=i; while(j<na && all[j].amax==all[i].amax) j++;
        int sz=j-i; nfam++; famsz_sum+=sz; if(sz>famsz_max)famsz_max=sz;
        /* shell of the smallest n in the family */
        uint64_t mn=all[i].n; for(int t=i+1;t<j;t++) if(all[t].n<mn)mn=all[t].n;
        int k=0; {uint64_t q=mn; while(q>>=1)k++;} if(k>=SHELLS)k=SHELLS-1; shell_seeds[k]++;
        i=j;
    }
    printf("\n    forward-merge families (distinct peak a_max): %d families over %d witnesses\n",nfam,na);
    printf("    mean family size %.2f, max family size %d\n",na?(double)famsz_sum/nfam:0,famsz_max);
    printf("    distinct critical seeds (families) per dyadic shell k (min-n of family):\n      ");
    for(int k=10;k<SHELLS;k++) if(shell_seeds[k]) printf("k%d:%d ",k,shell_seeds[k]);
    printf("\n    (bounded #seeds/shell => critical excursions are arithmetically sparse)\n");

    /* top families by amax: print members + ratio to smallest member */
    printf("\n    top families by peak a_max (members n and ratio to family-min):\n");
    int shown=0;
    for(int i=na-1;i>=0 && shown<6;){ unsigned __int128 am=all[i].amax; int j=i; while(j>=0 && all[j].amax==am) j--;
        /* family is (j+1 .. i) */
        int lo=j+1, hi=i; uint64_t mnn=all[lo].n; for(int t=lo;t<=hi;t++) if(all[t].n<mnn)mnn=all[t].n;
        double lam=log2((double)(double)am);
        printf("      a_max~2^%.1f  size %d:  ",lam,hi-lo+1);
        for(int t=lo;t<=hi && t<lo+8;t++) printf("%llu(%.4f) ",(unsigned long long)all[t].n,(double)all[t].n/mnn);
        printf("\n"); shown++; i=j;
    }

    /* deepest witness: excursion word + cylinder residue */
    {int bi=0; double br=-1; for(int i=0;i<na;i++){double r=all[i].B/log2((double)all[i].n); if(r>br){br=r;bi=i;}}
     wit_t*w=&all[bi];
     printf("\n(C) deepest witness n=%llu: B=%.2f ratio=%.4f m=%d D=%d maxrun(b=1)=%d\n",
        (unsigned long long)w->n,w->B,br,w->m,w->D,w->maxrun);
     /* replay to extract excursion word */
     unsigned __int128 x=w->n; while((x&1u)==0)x>>=1; printf("    excursion valuation word: ");
     for(int j=0;j<w->m && j<90;j++){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}printf("%d",b);x=t;}
     printf("\n    residue n mod 2^%d = %llu  (cylinder of the critical block)\n",
        w->D+1, (unsigned long long)((w->D+1<64)? (w->n & (((uint64_t)1<<(w->D+1))-1)) : w->n));
    }

    /* ---- (B) family recurrence ---- */
    acc_t g; memset(&g,0,sizeof g);
    for(int t=0;t<nth;t++)for(int ai=0;ai<NREC;ai++){ for(int c=0;c<16;c++)g.rechist[ai][c]+=A[t].rechist[ai][c]; if(A[t].recmax[ai]>g.recmax[ai])g.recmax[ai]=A[t].recmax[ai]; }
    printf("\n(B) family recurrence: locally-critical excursions per orbit (peak >= trough^2 / 2^A):\n");
    printf("    A   max/orbit   P(>=1)     P(>=2)     P(>=3)    mean\n");
    for(int ai=0;ai<NREC;ai++){ int64_t tot=0; double mean=0; int64_t ge1=0,ge2=0,ge3=0;
        for(int c=0;c<16;c++){tot+=g.rechist[ai][c]; mean+=(double)c*g.rechist[ai][c]; if(c>=1)ge1+=g.rechist[ai][c]; if(c>=2)ge2+=g.rechist[ai][c]; if(c>=3)ge3+=g.rechist[ai][c];}
        mean/=tot;
        printf("   %2d   %6d     %.3e  %.3e  %.3e  %.3f\n",ai,g.recmax[ai],(double)ge1/tot,(double)ge2/tot,(double)ge3/tot,mean);
    }
    printf("    (P(>=2) is the chaining probability: a single orbit hitting TWO locally-critical\n");
    printf("     excursions.  Small/bounded P(>=2) with no growth => families do NOT chain.)\n");

    free(all); for(int t=0;t<nth;t++)free(A[t].W); free(A);
    return 0;
}
