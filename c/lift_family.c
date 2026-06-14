/*
 * lift_family.c -- inverse-tree lift families of confinement records (SRCE manuscript §6.2)
 *
 * Part 3 found the top-40 confinement records merge into ~3 forward families (3 distinct
 * peaks). This deepens it: collect ALL confinement records with R_C = T_C/log2(n) above a
 * threshold over [1,X], cluster them by EXACT integer peak value (orbits at a common
 * integer coincide thereafter => same forward family), and for each family report the
 * generator (minimal seed), member count, and the 3^a 2^{-b} inverse-tree relations among
 * members.  The decisive Direction-B question: does the number of families per dyadic
 * shell stay O(1)?  If yes, a bound on the few generating excursions plus the lift
 * structure bounds all confinement depths.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o lift_family lift_family.c -lm
 * Usage:   ./lift_family [X] [Rmin]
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

typedef struct { uint64_t n; u128 peak; int depth; double R; int shell; } rec;
static rec *recs; static long nrec=0;

static int cmp_peak(const void*a,const void*b){ const rec*x=a,*y=b;
    if(x->peak<y->peak)return -1; if(x->peak>y->peak)return 1;
    return (x->n>y->n)-(x->n<y->n); }

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    double Rmin=(argc>2)?atof(argv[2]):7.5;
    int nth=omp_get_max_threads();
    printf("lift_family: X=%llu Rmin=%.2f threads=%d\n",(unsigned long long)X,Rmin,nth);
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
            if(R>=Rmin && nb<200000){ buf[nb].n=n; buf[nb].peak=peak; buf[nb].depth=best; buf[nb].R=R; buf[nb].shell=(int)log2((double)n); nb++; }
        }
        #pragma omp critical
        { for(long i=0;i<nb;i++){ long idx=nrec++; if(idx<MAXREC)recs[idx]=buf[i]; } }
    }
    if(nrec>MAXREC)nrec=MAXREC;
    printf("records with R_C >= %.2f : %ld\n",Rmin,nrec);
    if(nrec==0){printf("none; lower Rmin\n");return 0;}

    /* cluster by exact peak into families */
    qsort(recs,nrec,sizeof(rec),cmp_peak);
    typedef struct { u128 peak; uint64_t gen; int gshell; int members; int maxdepth; double maxR; double pheight; } fam;
    fam *F=malloc(sizeof(fam)*(nrec+1)); long nF=0;
    { long i=0;
      while(i<nrec){ long j=i; u128 pk=recs[i].peak; uint64_t gen=recs[i].n; int md=0; double mR=0;
        while(j<nrec && recs[j].peak==pk){ if(recs[j].n<gen)gen=recs[j].n; if(recs[j].depth>md)md=recs[j].depth; if(recs[j].R>mR)mR=recs[j].R; j++; }
        F[nF].peak=pk; F[nF].gen=gen; F[nF].gshell=(int)log2((double)gen); F[nF].members=(int)(j-i);
        F[nF].maxdepth=md; F[nF].maxR=mR; F[nF].pheight=log2((double)pk)-log2((double)gen); nF++; i=j; }
    }
    printf("total families (distinct exact peaks): %ld\n",nF);

    /* ===== SCALE-INVARIANCE: per-shell counts at fixed R_C thresholds ===== */
    double TH[6]={7.0,8.0,8.5,9.0,9.3,9.5};
    const double LRHO=log2(0.930);   /* geometric survival rate from pvt_19 */
    /* B: records per record-shell at each threshold (EV-law test: ~2^{(1+R_C log2 rho)k}) */
    long recsh[40][6]; memset(recsh,0,sizeof recsh);
    for(long k=0;k<nrec;k++){ int s=recs[k].shell; if(s<0||s>=40)continue;
        for(int t=0;t<6;t++) if(recs[k].R>=TH[t]) recsh[s][t]++; }
    /* A: FAMILIES (generators) per generator-shell at each threshold (Direction B) */
    long famsh[40][6]; memset(famsh,0,sizeof famsh);
    for(long a=0;a<nF;a++){ int s=F[a].gshell; if(s<0||s>=40)continue;
        for(int t=0;t<6;t++) if(F[a].maxR>=TH[t]) famsh[s][t]++; }

    printf("\n== EV-law test: RECORDS per record-shell at fixed R_C (predict ~2^{(1+R_C*log2 rho)k}) ==\n");
    printf("  predicted slope (per shell, log2 count): R_C=7:%.3f 8:%.3f 8.5:%.3f 9:%.3f 9.3:%.3f 9.5:%.3f\n",
        1+7*LRHO,1+8*LRHO,1+8.5*LRHO,1+9*LRHO,1+9.3*LRHO,1+9.5*LRHO);
    printf("  shell |  R>=7   R>=8  R>=8.5  R>=9  R>=9.3 R>=9.5\n");
    for(int s=20;s<40;s++){ long any=0; for(int t=0;t<6;t++)any+=recsh[s][t]; if(!any)continue;
        printf("   %3d  | %6ld %6ld %6ld %6ld %6ld %6ld\n",s,recsh[s][0],recsh[s][1],recsh[s][2],recsh[s][3],recsh[s][4],recsh[s][5]); }

    printf("\n== Direction B: FAMILIES (generators) per generator-shell at fixed R_C ==\n");
    printf("  shell |  R>=7   R>=8  R>=8.5  R>=9  R>=9.3 R>=9.5\n");
    for(int s=20;s<40;s++){ long any=0; for(int t=0;t<6;t++)any+=famsh[s][t]; if(!any)continue;
        printf("   %3d  | %6ld %6ld %6ld %6ld %6ld %6ld\n",s,famsh[s][0],famsh[s][1],famsh[s][2],famsh[s][3],famsh[s][4],famsh[s][5]); }
    printf("  (a threshold whose family count is FLAT across shells => O(1) generators/scale = Direction B holds)\n");

    /* ===== family-size growth vs generator-shell ===== */
    printf("\n== family-size growth: members per family by generator-shell ==\n");
    printf("  gshell | #families  mean members  max members\n");
    for(int s=20;s<40;s++){ long nf=0,sm=0,mx=0; for(long a=0;a<nF;a++) if(F[a].gshell==s){nf++;sm+=F[a].members;if(F[a].members>mx)mx=F[a].members;}
        if(nf) printf("   %3d   | %7ld     %8.2f      %6ld\n",s,nf,(double)sm/nf,mx); }

    /* top families table */
    for(long a=0;a<nF;a++)for(long b=a+1;b<nF;b++) if(F[b].members>F[a].members){fam t=F[a];F[a]=F[b];F[b]=t;}
    printf("\n== top 12 families by member count ==\n");
    printf("  rank  members  generator     gshell  maxdepth  maxR   pkheight\n");
    for(long a=0;a<nF && a<12;a++)
        printf("  %3ld   %6d   %-12llu  %4d    %4d    %.2f   %6.2f\n",
            a+1,F[a].members,(unsigned long long)F[a].gen,F[a].gshell,F[a].maxdepth,F[a].maxR,F[a].pheight);

    /* 3^a 2^b lift check on the largest family */
    uint64_t gmax=F[0].gen; u128 pmax=F[0].peak;
    printf("\nlargest family (gen %llu, %d members): member/gen ratios ~ 3^a 2^b:\n",(unsigned long long)gmax,F[0].members);
    int shown=0;
    for(long k=0;k<nrec && shown<8;k++) if(recs[k].peak==pmax && recs[k].n!=gmax){
        double d=log2((double)recs[k].n/(double)gmax); double bd=1e9; int ba=0,bb=0;
        for(int a=-18;a<=18;a++){double r=d-a*L3;double b=round(r);double dev=fabs(r-b);if(dev<bd){bd=dev;ba=a;bb=(int)b;}}
        printf("   n=%-13llu 2^%.3f ~ 3^%d 2^%d (dev %.5f)\n",(unsigned long long)recs[k].n,d,ba,bb,bd); shown++; }
    free(recs);free(F);
    return 0;
}
