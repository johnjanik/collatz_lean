/*
 * critical_census.c — critical-line census for the pointwise theorem (notes_7)
 *
 * B(n) = log2(max_t a_t / n) = -min_t w(t),  w = nu2 - log2 3 * nu3  (w(0)=0).
 * The Borel-Cantelli marginal line is B(n) ~ log2 n  (peak ~ n^2).  This tool
 * measures the SHAPE of the pointwise bound by combining the top notes_7 tests:
 *
 *  #1/#24  dyadic-shell exceedance  C_k(c) = #{n in [2^k,2^{k+1}) : B>=c log2 n}
 *          for c in {0.8,0.9,1.0,1.1,1.2}; heuristic C_k(1)~const, E_c~X^{1-c}.
 *  #23     dyadic block maxima  M_k = max_{n in I_k}(B(n) - log2 n).  M_k->-inf
 *          => power saving; M_k tight => exactly critical; M_k->+inf => exceeds n^2.
 *  #10     record minima of the gap  Delta(n)=log2 n - B(n) among large n.
 *  #2      minimal height per deficit  x_min(h)=min{n:B(n)>=h}; trend of
 *          log2 x_min(h)/h (==1 critical; >1+eps => power-saving height cost).
 *  #3/#29  witness taxonomy: for B>=0.95 log2 n store (n,B,ratio,m,D,slope,ones,
 *          maxrun); is the drawdown-block slope D/m concentrated at 3/2?
 *  #4/#6   renewal: per orbit, B-record ladder; mean time-gap per unit Delta B
 *          (do successive records get more expensive?).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o critical_census critical_census.c -lm
 * Usage:   ./critical_census [X]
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
#define NC 5
static const double CTH[NC]={0.8,0.9,1.0,1.1,1.2};
#define HMAX 48
#define WCAP 20000   /* per-thread witness capacity */

typedef struct { uint64_t n; float B, ratio; int m, D, ones, maxrun; } wit_t;

typedef struct {
    int64_t C[SHELLS][NC];
    double  Mk[SHELLS];          /* max(B-log2 n) per shell */
    int64_t cnt[SHELLS];
    uint64_t xmin[HMAX+1];       /* min n with B>=h */
    double ratio_max; uint64_t ratio_argn; float ratio_B;
    /* renewal */
    int64_t rhist[64];           /* #B-records per orbit (capped) */
    double dtsum, dbsum; int64_t dcnt;   /* sum dt, sum dB between consecutive records */
    /* witnesses */
    wit_t *W; int nw; int wover;
} acc_t;

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("critical_census: X=%llu threads=%d\n",(unsigned long long)X,nth);
    acc_t *A=calloc(nth,sizeof(acc_t));
    for(int t=0;t<nth;t++){ A[t].W=malloc(sizeof(wit_t)*WCAP); for(int h=0;h<=HMAX;h++)A[t].xmin[h]=0; for(int k=0;k<SHELLS;k++)A[t].Mk[k]=-1e18; }

    #pragma omp parallel
    {
        acc_t *a=&A[omp_get_thread_num()];
        static __thread int bb[300000];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; int K=0;
            while((x&1u)==0)x>>=1;
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}bb[K++]=b;x=t;}
            /* walk; B = -min w ; t* = argmin w ; drawdown block [0,t*) */
            double w=0,mn=0; int tstar=0; int D=0,Dstar=0;
            /* renewal: running max of u=-w => new B-record times */
            double urec=0; int nrec=0; double prevB=0; int prevt=0; double dts=0,dbs=0; int dc=0;
            for(int j=0;j<K;j++){
                w+=(double)bb[j]-LOG2_3; D+=bb[j];
                if(w<mn){mn=w; tstar=j+1; Dstar=D;}
                double u=-w;
                if(u>urec){ urec=u; nrec++;
                    if(nrec>1){ dts+=(j+1)-prevt; dbs+=(u-prevB); dc++; }
                    prevB=u; prevt=j+1; }
            }
            double B=-mn;
            int m=tstar;                 /* odd steps in ascending block */
            /* shell, ratio */
            int k=0;{uint64_t v=n;while(v>>=1)k++;} if(k>=SHELLS)k=SHELLS-1;
            double l2n=log2((double)n);
            a->cnt[k]++;
            for(int ci=0;ci<NC;ci++) if(B>=CTH[ci]*l2n) a->C[k][ci]++;
            double excess=B-l2n; if(excess>a->Mk[k])a->Mk[k]=excess;
            if(l2n>0){double r=B/l2n; if(r>a->ratio_max){a->ratio_max=r;a->ratio_argn=n;a->ratio_B=B;}}
            /* x_min(h) */
            int hb=(int)B; if(hb>HMAX)hb=HMAX;
            for(int h=1;h<=hb;h++) if(a->xmin[h]==0) a->xmin[h]=n;
            /* renewal record count */
            {int rr=nrec; if(rr>63)rr=63; a->rhist[rr]++; a->dtsum+=dts; a->dbsum+=dbs; a->dcnt+=dc;}
            /* witness: B >= 0.95 log2 n, n>=256 */
            if(n>=256 && B>=0.95*l2n && a->nw<WCAP){
                int ones=0,run=0,mx=0; for(int j=0;j<m;j++){ if(bb[j]==1){ones++;run++;if(run>mx)mx=run;} else run=0; }
                wit_t*ww=&a->W[a->nw++]; ww->n=n; ww->B=(float)B; ww->ratio=(float)(B/l2n);
                ww->m=m; ww->D=Dstar; ww->ones=ones; ww->maxrun=mx;
            } else if(n>=256 && B>=0.95*l2n) a->wover++;
        }
    }
    /* merge */
    acc_t g; memset(&g,0,sizeof g); for(int k=0;k<SHELLS;k++)g.Mk[k]=-1e18; for(int h=0;h<=HMAX;h++)g.xmin[h]=0;
    g.ratio_max=0; int totover=0; int totw=0;
    for(int t=0;t<nth;t++){acc_t*a=&A[t];
        for(int k=0;k<SHELLS;k++){g.cnt[k]+=a->cnt[k]; if(a->Mk[k]>g.Mk[k])g.Mk[k]=a->Mk[k]; for(int c=0;c<NC;c++)g.C[k][c]+=a->C[k][c];}
        for(int h=0;h<=HMAX;h++) if(a->xmin[h]&&(g.xmin[h]==0||a->xmin[h]<g.xmin[h])) g.xmin[h]=a->xmin[h];
        if(a->ratio_max>g.ratio_max){g.ratio_max=a->ratio_max;g.ratio_argn=a->ratio_argn;g.ratio_B=a->ratio_B;}
        for(int i=0;i<64;i++)g.rhist[i]+=a->rhist[i]; g.dtsum+=a->dtsum;g.dbsum+=a->dbsum;g.dcnt+=a->dcnt;
        totover+=a->wover; totw+=a->nw;
    }

    /* ---- #1/#24 dyadic shell exceedance ---- */
    printf("\n#1/#24 dyadic-shell exceedance C_k(c)=#{n in [2^k,2^{k+1}): B>=c log2 n}\n");
    printf("   k    #n        C_k(0.8)  C_k(0.9)  C_k(1.0)  C_k(1.1)  C_k(1.2)\n");
    for(int k=4;k<SHELLS;k++){ if(g.cnt[k]<1000)continue;
        printf("  %2d %10lld   %8lld  %8lld  %8lld  %8lld  %8lld\n",k,(long long)g.cnt[k],
            (long long)g.C[k][0],(long long)g.C[k][1],(long long)g.C[k][2],(long long)g.C[k][3],(long long)g.C[k][4]);
    }
    /* cumulative E_c(X) and E_1/log X */
    int64_t E[NC]={0,0,0,0,0}; for(int k=0;k<SHELLS;k++)for(int c=0;c<NC;c++)E[c]+=g.C[k][c];
    printf("   cumulative E_c(X): c=0.8:%lld  0.9:%lld  1.0:%lld  1.1:%lld  1.2:%lld\n",
        (long long)E[0],(long long)E[1],(long long)E[2],(long long)E[3],(long long)E[4]);
    printf("   E_1(X)/log2 X = %.3f   (heuristic: C_k(1)~const, E_1~C log X)\n",E[2]/log2((double)X));
    printf("   max_n B(n)/log2 n = %.4f at n=%llu (B=%.2f)  [<1 => B<=log2 n+O(1) holds in data]\n",
        g.ratio_max,(unsigned long long)g.ratio_argn,g.ratio_B);

    /* ---- #23 dyadic block maxima M_k ---- */
    printf("\n#23 dyadic block maxima M_k = max_{n in I_k}(B(n)-log2 n):\n");
    printf("   k :  M_k     (trend: ->-inf power-saving; tight exactly critical; ->+inf exceeds n^2)\n");
    for(int k=4;k<SHELLS;k++){ if(g.cnt[k]<1000)continue; printf("  %2d : %+7.3f\n",k,g.Mk[k]); }

    /* ---- #2 minimal height per deficit ---- */
    printf("\n#2 minimal height x_min(h)=min{n:B(n)>=h}, and log2 x_min(h)/h:\n");
    printf("    h   x_min(h)        log2 x_min   ratio\n");
    for(int h=2;h<=HMAX;h++){ if(!g.xmin[h])continue; double lx=log2((double)g.xmin[h]);
        printf("   %2d   %12llu    %7.3f    %.4f\n",h,(unsigned long long)g.xmin[h],lx,lx/h); }
    printf("   (ratio ~1 => exactly critical x_min~2^h; ratio drifting >1+eps => height-cost\n");
    printf("    power-saving B(n)<=(1-eps)log2 n, which would KILL the harmonic divergence.)\n");

    /* ---- #4/#6 renewal ---- */
    printf("\n#4/#6 B-record renewal: mean B-records/orbit, time-cost per unit Delta B:\n");
    {int64_t tot=0; double mean=0; for(int i=0;i<64;i++){tot+=g.rhist[i];mean+=(double)i*g.rhist[i];}mean/=tot;
     printf("   mean #B-records/orbit = %.2f ; mean Delta t / Delta B (between consecutive records) = %.3f\n",
        mean, g.dbsum>0?g.dtsum/g.dbsum:0);
     printf("   (each new unit of B costs ~%.2f odd steps; bounded => linear renewal, not accelerating.)\n",
        g.dbsum>0?g.dtsum/g.dbsum:0);}

    /* ---- #3/#29 witness taxonomy ---- */
    printf("\n#3/#29 critical-line witnesses (B>=0.95 log2 n, n>=256): stored %d (+%d overflow)\n",totw,totover);
    /* gather all witnesses, sort by ratio desc, print top 25; slope histogram */
    wit_t *all=malloc(sizeof(wit_t)*(size_t)(totw+1)); int na=0;
    for(int t=0;t<nth;t++)for(int i=0;i<A[t].nw;i++)all[na++]=A[t].W[i];
    /* simple partial selection: print the 25 with largest ratio */
    printf("    top witnesses by ratio B/log2 n:\n");
    printf("       n          B      ratio   m     D    slope   ones  maxrun\n");
    for(int p=0;p<25 && p<na;p++){ int bi=p; for(int i=p+1;i<na;i++) if(all[i].ratio>all[bi].ratio) bi=i;
        wit_t tmp=all[p];all[p]=all[bi];all[bi]=tmp; wit_t*w=&all[p];
        printf("   %10llu  %6.2f  %.4f  %3d %5d  %.4f   %3d   %3d\n",
            (unsigned long long)w->n,w->B,w->ratio,w->m,w->D, w->m? (double)w->D/w->m:0, w->ones,w->maxrun); }
    /* slope concentration among witnesses with m>=8 (ask: is D/m ~ 3/2 ?) */
    {int64_t near32=0, near10=0, other=0, tot=0;
     for(int i=0;i<na;i++){ if(all[i].m<8)continue; double s=(double)all[i].D/all[i].m; tot++;
        if(fabs(s-1.5)<0.06)near32++; else if(fabs(s-1.0)<0.06)near10++; else other++; }
     if(tot)printf("    drawdown-block slope among witnesses (m>=8): D/m~3/2: %.1f%%  ~1: %.1f%%  other: %.1f%%  (n=%lld)\n",
        100.0*near32/tot,100.0*near10/tot,100.0*other/tot,(long long)tot);}
    free(all);
    for(int t=0;t<nth;t++)free(A[t].W); free(A);
    return 0;
}
