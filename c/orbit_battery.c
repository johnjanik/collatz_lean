/*
 * orbit_battery.c — orbit-statistics battery (notes_5 #2,#6,#15,#31,#38, partial #7)
 *
 *  #2  Tail of N(n)=sup_k S_k: histogram of log2 N, survival fn, Hill estimator.
 *  #6  Longest below-equilibrium block L_theta(X)=max_n max{m: D_m/m<=theta} for
 *      a grid of thresholds theta; tests c_theta*log X growth.
 *  #15 Deficit ladder: number of record-deficit times per orbit (renewal count);
 *      distribution and max.
 *  #31 Height-conditioned valuation P_h(b=j) over a_t in [2^h,2^{h+1}); does the
 *      free regime become more Haar (geometric) with height?
 *  #38 Extremal index of hard-danger (b=1) events via the runs estimator
 *      theta ~ (#runs)/(#events): clustering of rare dangerous events.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o orbit_battery orbit_battery.c -lm
 * Usage:   ./orbit_battery [X]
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
static double g3[128];
#define NLOGN 400         /* log2 N histogram, bins of 0.1 from 0 to 40 */
#define NTH   6           /* theta thresholds */
static const double THv[NTH]={1.1,1.2,1.3,1.4,1.5,LOG2_3};
#define HBINS 70          /* height bins floor(log2 a_t) */
#define BMX 24
#define LADMAX 60

typedef struct {
    int64_t logN[NLOGN];
    int    Ltheta[NTH];                 /* max below-eq block length per threshold */
    int64_t ladhist[LADMAX+1]; int maxlad;
    int64_t hb[HBINS][BMX+1];           /* height-conditioned valuation counts */
    int64_t b1_events, b1_runs;         /* extremal index */
} acc_t;

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    for(int b=0;b<128;b++)g3[b]=3.0*exp2(-(double)b);
    int nth=omp_get_max_threads();
    printf("orbit_battery: X=%llu threads=%d\n",(unsigned long long)X,nth);
    acc_t *A=calloc(nth,sizeof(acc_t));

    #pragma omp parallel
    {
        acc_t *a=&A[omp_get_thread_num()];
        static __thread int bb[200000]; static __thread int hh[200000];
        static __thread double yv[200001]; static __thread int stk[200001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; int K=0;
            while((x&1u)==0)x>>=1;
            while(x!=1&&K<200000){
                /* height bin of current odd value */
                int hb=0;{unsigned __int128 v=x;while(v>>=1)hb++;} if(hb>=HBINS)hb=HBINS-1; hh[K]=hb;
                unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}bb[K++]=b;x=t;
            }
            /* #2 N(n) */
            double S=1,Nn=1; for(int j=0;j<K;j++){S=1+g3[bb[j]]*S;if(S>Nn)Nn=S;}
            int lb=(int)(log2(Nn)/0.1); if(lb<0)lb=0; if(lb>=NLOGN)lb=NLOGN-1; a->logN[lb]++;
            /* #6 longest below-eq block per threshold: longest [i,j) with mean(b)<=th.
               y_j = D_j - th*j (D_0=0); want longest j-i with y_j <= y_i.
               Build a stack of strictly-decreasing y (left to right), then scan j
               from the right popping while y[stack.top] >= y[j]. O(K). */
            for(int ti=0;ti<NTH;ti++){double th=THv[ti];
                double D=0; for(int j=0;j<=K;j++){ yv[j]=D-th*j; if(j<K)D+=bb[j]; }
                int sp=0; stk[sp++]=0;
                for(int j=1;j<=K;j++) if(yv[j]<yv[stk[sp-1]]) stk[sp++]=j;
                int best=0;
                for(int j=K;j>=1;j--){ while(sp>0 && yv[stk[sp-1]]>=yv[j]){ int len=j-stk[sp-1]; if(len>best)best=len; sp--; } }
                if(best>a->Ltheta[ti])a->Ltheta[ti]=best;
            }
            /* #15 deficit ladder records */
            {long nu2=0,nu3=0,dmax=-1000000;int lad=0;
             for(int j=0;j<K;j++){nu3++;nu2+=bb[j];long def=2*nu3-nu2;if(def>dmax){dmax=def;lad++;}}
             if(lad>LADMAX)lad=LADMAX; a->ladhist[lad]++; if(lad>a->maxlad)a->maxlad=lad;}
            /* #31 height-conditioned valuation */
            for(int j=0;j<K;j++){int b=bb[j];if(b<=BMX)a->hb[hh[j]][b]++;}
            /* #38 extremal index: b=1 events and runs */
            for(int j=0;j<K;j++) if(bb[j]==1){a->b1_events++; if(j==0||bb[j-1]!=1)a->b1_runs++;}
        }
    }
    acc_t g; memset(&g,0,sizeof g);
    for(int t=0;t<nth;t++){acc_t*a=&A[t];
        for(int i=0;i<NLOGN;i++)g.logN[i]+=a->logN[i];
        for(int i=0;i<NTH;i++)if(a->Ltheta[i]>g.Ltheta[i])g.Ltheta[i]=a->Ltheta[i];
        for(int i=0;i<=LADMAX;i++)g.ladhist[i]+=a->ladhist[i]; if(a->maxlad>g.maxlad)g.maxlad=a->maxlad;
        for(int h=0;h<HBINS;h++)for(int b=0;b<=BMX;b++)g.hb[h][b]+=a->hb[h][b];
        g.b1_events+=a->b1_events; g.b1_runs+=a->b1_runs;}

    /* #2 tail */
    int64_t tot=0;for(int i=0;i<NLOGN;i++)tot+=g.logN[i];
    printf("\n#2 N(n) tail  P(log2 N >= y):  (Hill alpha on upper tail)\n");
    int64_t cum=0; double prevy=0,prevS=0; int printed=0;
    for(int i=NLOGN-1;i>=0;i--){cum+=g.logN[i]; if(g.logN[i]==0)continue;}
    cum=0;
    for(int i=NLOGN-1;i>=0;i--){cum+=g.logN[i]; double y=i*0.1; double S=(double)cum/tot;
        if(S>1e-7 && S<1e-1 && (i%20==0)){printf("   log2N>=%4.1f : P=%.3e  (N>=%.2e)\n",y,S,exp2(y));printed++;}}
    /* Hill estimator on N = 2^{log2N}: alpha = 1/mean(ln(N_i/N_thresh)) over top tail.
       approximate from the histogram: pick threshold at P~1e-3 */
    {double yth=0; int64_t c2=0; for(int i=NLOGN-1;i>=0;i--){c2+=g.logN[i]; if((double)c2/tot>=1e-3){yth=i*0.1;break;}}
     double sumln=0; int64_t cnt=0;
     for(int i=NLOGN-1;i>=0;i--){double y=i*0.1; if(y<yth)break; sumln += g.logN[i]*((y-yth)*0.6931); cnt+=g.logN[i];}
     double alpha = cnt? 1.0/(sumln/cnt) : 0;
     printf("   Hill tail index alpha ~ %.3f  (alpha~1 <=> P(N>=x)~C/x, the annealed-critical tail)\n",alpha);}

    /* #6 */
    printf("\n#6 longest below-equilibrium block L_theta(X) (D_m/m <= theta):\n");
    for(int ti=0;ti<NTH;ti++)printf("   theta=%.3f : L=%d   (L/ln X = %.2f)\n",THv[ti],g.Ltheta[ti],g.Ltheta[ti]/log((double)X));

    /* #15 */
    printf("\n#15 deficit-ladder record count per orbit: max=%d\n",g.maxlad);
    {int64_t lt=0;double mean=0;for(int i=0;i<=LADMAX;i++){lt+=g.ladhist[i];mean+=(double)i*g.ladhist[i];}mean/=lt;
     printf("   mean ladder records = %.2f; distribution tail:",mean);
     for(int i=g.maxlad;i>=g.maxlad-6&&i>=0;i--)printf(" P(%d)=%.1e",i,(double)g.ladhist[i]/lt);printf("\n");}

    /* #31 height-conditioned valuation: P_h(b=1), E_h[v2] */
    printf("\n#31 height-conditioned valuation (free regime -> Haar with height?):\n");
    printf("   log2(a)   P(b=1)   E[v2]   (Haar: 0.5, 2.0)\n");
    for(int h=4;h<HBINS;h+=6){int64_t tt=0,e=0,e1=0;for(int b=0;b<=BMX;b++){tt+=g.hb[h][b];e+=(int64_t)b*g.hb[h][b];if(b==1)e1+=g.hb[h][b];}
        if(tt<10000)continue; printf("   %5d   %.4f   %.4f\n",h,(double)e1/tt,(double)e/tt);}

    /* #38 extremal index */
    double theta_ei = g.b1_events? (double)g.b1_runs/g.b1_events : 0;
    printf("\n#38 extremal index of hard-danger (b=1) events: theta ~ runs/events = %.4f\n",theta_ei);
    printf("   (theta~1 => near-independent rare events; theta<<1 => clustered.  P(b=1)=1/2,\n");
    printf("    runs/events = P(prev != 1) = 1/2 if independent.)\n");
    free(A);
    return 0;
}
