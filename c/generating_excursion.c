/*
 * generating_excursion.c -- minimal generating excursions & inverse-Collatz trees (SRCE)
 *
 * The confinement records cluster into families (by exact peak) that are O(1) per scale
 * with members ~ 3^a 2^b inverse-Collatz lifts of a generator.  This tool identifies, for
 * the top families, the PRIMITIVE generating excursion and its inverse-Collatz tree:
 *
 *   1. Generator g = minimal record seed reaching the family peak P; primitive excursion
 *      g -> P (length to peak, height log2(P/g), valuation word).
 *   2. Member funnelling: what fraction of family members' orbits actually pass THROUGH g
 *      (=> the family is the inverse-Collatz tree rooted at g, the object a recursive
 *      ranking would induct on), and the forward-step depth from member to g.
 *   3. Generator nesting/primitivity: which generators lie on the forward orbit of a
 *      deeper generator (deep excursions seed shallower ones on the way down); the
 *      primitive generators are those downstream of none.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o generating_excursion generating_excursion.c -lm
 * Usage:   ./generating_excursion [X] [Rmin] [topK]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned __int128 u128;
static const double L3=1.5849625007211561815;
#define UF 12.0
#define CC 2.0
#define MAXREC 4000000

typedef struct { uint64_t n; u128 peak; int depth; double R; } rec;
static rec *recs; static long nrec=0;

static int cmp_peak(const void*a,const void*b){ const rec*x=a,*y=b;
    if(x->peak<y->peak)return -1; if(x->peak>y->peak)return 1;
    return (x->n>y->n)-(x->n<y->n); }

/* does the Syracuse orbit of m pass through value g?  returns #odd-steps to g, or -1 */
static int orbit_hits(uint64_t m, uint64_t g){
    u128 x=m; int s=0;
    while(x!=1 && s<100000){ if(x==(u128)g) return s; if(x<(u128)g && x<(u128)m && s>0) { /* keep going: may still hit g after dip */ }
        u128 t=3*x+1; while((t&1)==0)t>>=1; x=t; s++; if(x==(u128)g)return s; }
    return -1;
}

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    double Rmin=(argc>2)?atof(argv[2]):7.0;
    int topK=(argc>3)?atoi(argv[3]):12;
    int nth=omp_get_max_threads();
    printf("generating_excursion: X=%llu Rmin=%.2f topK=%d threads=%d\n",(unsigned long long)X,Rmin,topK,nth);
    recs=malloc(sizeof(rec)*MAXREC);

    #pragma omp parallel
    {
        static __thread double u[300001];
        static __thread rec buf[200000]; long nb=0;
        #pragma omp for schedule(dynamic,200000) nowait
        for(uint64_t n=1;n<=X;n+=2){
            u128 x=n; int K=0; double w=0; u[0]=log2((double)n); u128 peak=n;
            while(x!=1&&K<300000){u128 t=3*x+1;int bb=0;while((t&1)==0){t>>=1;bb++;}w+=(double)bb-L3;u[K+1]=log2((double)n)-w;x=t;if(x>peak)peak=x;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<60)continue;
            double R=best/log2((double)n);
            if(R>=Rmin && nb<200000){ buf[nb].n=n; buf[nb].peak=peak; buf[nb].depth=best; buf[nb].R=R; nb++; }
        }
        #pragma omp critical
        { for(long i=0;i<nb;i++){ long idx=nrec++; if(idx<MAXREC)recs[idx]=buf[i]; } }
    }
    if(nrec>MAXREC)nrec=MAXREC;
    qsort(recs,nrec,sizeof(rec),cmp_peak);

    /* build families */
    typedef struct { u128 peak; uint64_t gen; int members; double maxR; long first,cnt; } fam;
    fam *F=malloc(sizeof(fam)*(nrec+1)); long nF=0;
    { long i=0; while(i<nrec){ long j=i; u128 pk=recs[i].peak; uint64_t gen=recs[i].n; double mR=0;
        while(j<nrec && recs[j].peak==pk){ if(recs[j].n<gen)gen=recs[j].n; if(recs[j].R>mR)mR=recs[j].R; j++; }
        F[nF].peak=pk; F[nF].gen=gen; F[nF].members=(int)(j-i); F[nF].maxR=mR; F[nF].first=i; F[nF].cnt=j-i; nF++; i=j; } }
    printf("records %ld -> families %ld\n",nrec,nF);
    /* sort families by members desc */
    for(long a=0;a<nF;a++)for(long b=a+1;b<nF;b++) if(F[b].members>F[a].members){fam t=F[a];F[a]=F[b];F[b]=t;}

    /* ===== per-family: primitive excursion + member funnelling ===== */
    printf("\n== top %d families: primitive generating excursion & inverse-tree funnelling ==\n",topK);
    printf("  generator      members  exc.len  height  thru-g%%  med.depth  valuation word (to peak, capped)\n");
    for(long a=0;a<nF && a<topK;a++){
        uint64_t g=F[a].gen; u128 P=F[a].peak;
        /* primitive excursion g -> P: steps to peak, height, word */
        u128 x=g; int steps=0,toPeak=0; u128 pk=g; int wlen=0; static int word[2000];
        while(x!=1 && steps<100000){ u128 t=3*x+1; int b=0; while((t&1)==0){t>>=1;b++;}
            if(steps<2000)word[steps]=b;
            x=t; steps++; if(x>pk){pk=x;toPeak=steps;} if(x==P){/* reached peak value */} }
        double height=log2((double)P)-log2((double)g);
        /* member funnelling: fraction of family members whose orbit passes through g */
        long thru=0,tot=0; int depths[4096],nd=0;
        for(long r=F[a].first; r<F[a].first+F[a].cnt; r++){ uint64_t m=recs[r].n; if(m==g)continue; tot++;
            int d=orbit_hits(m,g); if(d>=0){thru++; if(nd<4096)depths[nd++]=d;} }
        /* median depth */
        int med=0; if(nd){ for(int i=0;i<nd;i++)for(int j=i+1;j<nd;j++) if(depths[j]<depths[i]){int t2=depths[i];depths[i]=depths[j];depths[j]=t2;} med=depths[nd/2]; }
        printf("  %-12llu   %6d   %5d   %5.1f   %5.0f%%    %5d     ",
            (unsigned long long)g,F[a].members,toPeak,height, tot?100.0*thru/tot:0.0, med);
        for(int i=0;i<toPeak && i<24;i++)printf("%d",word[i]>9?9:word[i]);
        printf("%s\n", toPeak>24?"...":"");
    }

    /* ===== generator nesting: which generators lie on a deeper generator's orbit ===== */
    printf("\n== generator nesting (deep excursions seeding shallower ones on descent) ==\n");
    long nprimitive=0;
    /* consider top 40 generators; for each, is it on the forward orbit of a larger-peak generator? */
    int NG = nF<60?(int)nF:60;
    long nested=0;
    for(int a=0;a<NG;a++){ uint64_t g=F[a].gen; int isnested=0;
        for(int b=0;b<NG;b++){ if(b==a)continue; if(F[b].peak<=F[a].peak)continue; /* deeper family */
            if(orbit_hits(F[b].gen, g)>=0){ isnested=1; break; } }
        if(isnested)nested++; else nprimitive++;
    }
    printf("  among top %d families: %ld primitive generators, %ld nested (downstream of a deeper one)\n",
        NG,nprimitive,nested);
    printf("  => primitive generators are the irreducible cores; a recursive ranking inducts on these.\n");
    free(recs);free(F);
    return 0;
}
