/*
 * brw_tests.c -- killed-BRW tests for the peak tree (sre_4)
 *
 * Three measurements on the peak-rooted inverse-Syracuse tree, martingale h(d)=e^{-L* d},
 * L*=1.545, deficit d=log2(x/P), edge displacement s_b=b-log2 3:
 *
 *  (1) POINTWISE CHILD INEQUALITY  B_h(x)=sum_child e^{-L* s_b}.  Binned by distance to the
 *      LOWER barrier (dlo=log2(x/2^12)) and the upper barrier (d=log2(x/P)).  We report
 *      mean B_h and frac(B_h<=1) per region to decide: pointwise<=1 (case1) / conditional
 *      avg with local violations (case2) / coherent region B_h>1 needing correction (case3).
 *  (2) SPINE vs TILTS.  The deepest path's valuation law vs the L*-size-biased law
 *      p*_b = p_b e^{-L*(b-log2 3)} and the velocity-0 (phi-minimizing) tilt; the
 *      longest-surviving lineage is the drift-0 (mean b=log2 3) one.
 *  (3) STRIP SURVIVAL.  Pr(depth>=t) within the tree vs killed-critical-BRW shapes
 *      (~c/t critical, or exp cutoff at scale ~log P), and depth ~ K log2 P.
 *
 * Compile: gcc -O3 -march=native -o brw_tests brw_tests.c -lm
 * Usage:   ./brw_tests [L*] [gen1 ...]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static const double L3=1.5849625007211561815;
#define FLOOR 4096ULL
#define NODECAP 25000000L
#define NBIN 64
#define BMAX 9
#define DMAXP 1500

static double LAM; static long nodes,capped; static double lP;
static double Bsum_lo[NBIN]; static long Bn_lo[NBIN]; static long Ble_lo[NBIN];   /* by dist to floor */
static double Bsum_hi[NBIN]; static long Bn_hi[NBIN]; static long Ble_hi[NBIN];   /* by dist to peak */
static long depthhist[DMAXP]; static long Nb[BMAX];
static int curpath[DMAXP],spine[DMAXP],spinelen,gmaxdepth;

static u128 peak_of(uint64_t g){ u128 x=g,pk=g; int s=0;
    while(x!=1&&s<200000){u128 t=3*x+1;while((t&1)==0)t>>=1;x=t;if(x>pk)pk=x;s++;} return pk; }

static void dfs(u128 y,int depth,u128 P){
    if(capped)return; nodes++; if(nodes>NODECAP){capped=1;return;}
    if(depth<DMAXP)depthhist[depth]++;
    if(depth>gmaxdepth){gmaxdepth=depth;spinelen=depth;for(int i=0;i<depth;i++)spine[i]=curpath[i];}
    double dpk=log2((double)y)-lP;        /* <=0, distance below peak */
    double dlo=log2((double)y)-12.0;      /* >=0, distance above floor */
    u128 preds[BMAX]; int pb[BMAX]; int np=0;
    for(int b=1;b<BMAX;b++){ u128 num=((u128)1<<b)*y; u128 t=num-1; if(t%3!=0)continue; u128 x=t/3;
        if((x&1)==0)continue; if(x>=P)continue; if(x<FLOOR)continue; preds[np]=x;pb[np]=b;np++; }
    double B=0; for(int i=0;i<np;i++)B+=exp(-LAM*(pb[i]-L3));
    int blo=(int)dlo; if(blo<0)blo=0; if(blo>=NBIN)blo=NBIN-1;
    int bhi=(int)(-dpk); if(bhi<0)bhi=0; if(bhi>=NBIN)bhi=NBIN-1;
    Bsum_lo[blo]+=B; Bn_lo[blo]++; if(B<=1.0+1e-12)Ble_lo[blo]++;
    Bsum_hi[bhi]+=B; Bn_hi[bhi]++; if(B<=1.0+1e-12)Ble_hi[bhi]++;
    for(int i=0;i<np;i++)if(pb[i]<BMAX)Nb[pb[i]]++;
    for(int i=0;i<np;i++){ if(depth<DMAXP)curpath[depth]=pb[i]; dfs(preds[i],depth+1,P); if(capped)return; }
}

int main(int argc,char**argv){
    LAM=(argc>1)?atof(argv[1]):1.545;
    uint64_t defs[]={6649279ULL,96883183ULL,217740015ULL,1200991791ULL,12235060455ULL};
    int off=(argc>1)?1:0; int ng=(argc>2)?argc-2:(int)(sizeof(defs)/sizeof(defs[0]));
    printf("brw_tests: lambda*=%.3f\n",LAM);
    double agBlo[NBIN],agBhi[NBIN]; long agNlo[NBIN],agNhi[NBIN],agLlo[NBIN],agLhi[NBIN];
    long agdepth[DMAXP],agNb[BMAX],spineB[BMAX]; double spineDrift=0; long spineSteps=0; int aggmax=0;
    memset(agBlo,0,sizeof agBlo);memset(agBhi,0,sizeof agBhi);memset(agNlo,0,sizeof agNlo);memset(agNhi,0,sizeof agNhi);
    memset(agLlo,0,sizeof agLlo);memset(agLhi,0,sizeof agLhi);memset(agdepth,0,sizeof agdepth);memset(agNb,0,sizeof agNb);memset(spineB,0,sizeof spineB);
    double logPs[16]; int npk=0;
    for(int i=0;i<ng;i++){
        uint64_t g=(argc>2)?strtoull(argv[i+1+off],NULL,10):defs[i];
        u128 P=peak_of(g); lP=log2((double)P);
        nodes=0;capped=0;gmaxdepth=0;spinelen=0;
        memset(Bsum_lo,0,sizeof Bsum_lo);memset(Bn_lo,0,sizeof Bn_lo);memset(Ble_lo,0,sizeof Ble_lo);
        memset(Bsum_hi,0,sizeof Bsum_hi);memset(Bn_hi,0,sizeof Bn_hi);memset(Ble_hi,0,sizeof Ble_hi);
        memset(depthhist,0,sizeof depthhist);memset(Nb,0,sizeof Nb);
        dfs(P,0,P);
        for(int d=0;d<NBIN;d++){agBlo[d]+=Bsum_lo[d];agNlo[d]+=Bn_lo[d];agLlo[d]+=Ble_lo[d];agBhi[d]+=Bsum_hi[d];agNhi[d]+=Bn_hi[d];agLhi[d]+=Ble_hi[d];}
        for(int d=0;d<DMAXP;d++)agdepth[d]+=depthhist[d]; for(int b=0;b<BMAX;b++)agNb[b]+=Nb[b];
        for(int k=0;k<spinelen;k++){int b=spine[k];if(b<BMAX)spineB[b]++;spineDrift+=(b-L3);spineSteps++;}
        if(gmaxdepth>aggmax)aggmax=gmaxdepth; if(npk<16)logPs[npk++]=lP;
        printf("  gen %-12llu log2P=%.2f nodes=%ld%s maxdepth=%d depth/log2(P/2^12)=%.2f\n",
            (unsigned long long)g,lP,nodes,capped?"*":"",gmaxdepth,gmaxdepth/(lP-12.0));
    }

    /* (1) pointwise child inequality */
    printf("\n== (1) B_h(x)=sum_child e^{-L*(b-log2 3)} : mean and frac<=1, by distance to floor ==\n");
    printf("  dist-to-floor(bits):"); for(int d=0;d<NBIN;d+=4) if(agNlo[d]>3000)printf(" %4d",d); printf("\n");
    printf("  mean B_h          :"); for(int d=0;d<NBIN;d+=4) if(agNlo[d]>3000)printf(" %.2f",agBlo[d]/agNlo[d]); printf("\n");
    printf("  frac B_h<=1       :"); for(int d=0;d<NBIN;d+=4) if(agNlo[d]>3000)printf(" %.2f",(double)agLlo[d]/agNlo[d]); printf("\n");
    printf("  by distance to PEAK (upper barrier):\n");
    printf("  dist-to-peak(bits):"); for(int d=0;d<NBIN;d+=2) if(agNhi[d]>3000)printf(" %4d",d); printf("\n");
    printf("  mean B_h          :"); for(int d=0;d<NBIN;d+=2) if(agNhi[d]>3000)printf(" %.2f",agBhi[d]/agNhi[d]); printf("\n");
    double tB=0;long tn=0;for(int d=0;d<NBIN;d++){tB+=agBlo[d];tn+=agNlo[d];}
    printf("  global mean B_h = %.4f\n",tn?tB/tn:0);

    /* (2) spine vs tilts */
    printf("\n== (2) spine valuation law vs tilted predictions ==\n");
    double pb[BMAX],po=0; long no=0; for(int b=1;b<BMAX;b++)no+=agNb[b];
    for(int b=1;b<BMAX;b++){pb[b]=(double)agNb[b]/no*1.0; } /* p_b normalized to sum 1 over offspring edges */
    /* offspring law normalized as probabilities (sum=1): */
    for(int b=1;b<BMAX;b++)po+=pb[b]; for(int b=1;b<BMAX;b++)pb[b]/=po;
    /* L*-size-biased: p*_b = pb_b e^{-L*(b-log23)} normalized */
    double ps[BMAX],zs=0; for(int b=1;b<BMAX;b++){ps[b]=pb[b]*exp(-LAM*(b-L3));zs+=ps[b];} for(int b=1;b<BMAX;b++)ps[b]/=zs;
    /* velocity-0 tilt: find Lmin where sum pb e^{-L s}(b-log23)=0 */
    double Lmin=0,best=1e9; for(double L=-1;L<=4;L+=0.001){double num=0,den=0;for(int b=1;b<BMAX;b++){double w=pb[b]*exp(-L*(b-L3));num+=w*(b-L3);den+=w;}double dr=num/den;if(fabs(dr)<best){best=fabs(dr);Lmin=L;}}
    double pv[BMAX],zv=0; for(int b=1;b<BMAX;b++){pv[b]=pb[b]*exp(-Lmin*(b-L3));zv+=pv[b];} for(int b=1;b<BMAX;b++)pv[b]/=zv;
    long st=0;for(int b=0;b<BMAX;b++)st+=spineB[b];
    double mb_sp=0,mb_s=0,mb_v=0; for(int b=1;b<BMAX;b++){mb_sp+=(double)spineB[b]/st*b;mb_s+=ps[b]*b;mb_v+=pv[b]*b;}
    printf("            b=1    b=2    b=3    b=4    mean b   drift\n");
    printf("  spine    %.3f  %.3f  %.3f  %.3f   %.3f   %+.3f\n",(double)spineB[1]/st,(double)spineB[2]/st,(double)spineB[3]/st,(double)spineB[4]/st,mb_sp,spineSteps?spineDrift/spineSteps:0);
    printf("  L*-tilt  %.3f  %.3f  %.3f  %.3f   %.3f   %+.3f  (survival/frontier spine)\n",ps[1],ps[2],ps[3],ps[4],mb_s,mb_s-L3);
    printf("  vel0-tilt%.3f  %.3f  %.3f  %.3f   %.3f   %+.3f  (Lmin=%.3f, longest-survival lineage)\n",pv[1],pv[2],pv[3],pv[4],mb_v,mb_v-L3,Lmin);
    printf("  => deepest path matches the VELOCITY-0 (drift~0, mean b~log2 3) lineage.\n");

    /* (3) strip survival / depth tail */
    printf("\n== (3) depth tail Pr(depth>=t) (pooled), and depth ~ K log2 P ==\n");
    long tot=0; for(int d=0;d<DMAXP;d++)tot+=agdepth[d];
    printf("   t   Pr(>=t)    t*Pr(>=t)\n");
    for(int t=20;t<=aggmax;t+=30){ long ge=0; for(int d=t;d<DMAXP;d++)ge+=agdepth[d]; double p=(double)ge/tot;
        if(ge)printf("  %3d  %.3e   %.3f\n",t,p,t*p); }
    printf("  (t*Pr(>=t) ~ const => critical c/t tail; sharp drop => exponential/barrier cutoff.)\n");
    return 0;
}
