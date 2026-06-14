/*
 * cluster_lyapunov.c -- search for a block Lyapunov/drift functional (pvt_21)
 *
 * pvt_21's highest-value experiment: find a block functional Q_m with POSITIVE DRIFT during
 * stabilized confinement that is also BOUNDED ABOVE (positivity/height) -- a contradiction
 * shape proving the Cluster Extinction Lemma.  Candidates (natural-log, A_m/3^m via the
 * convergent sum AS_m = sum_{j<m} 2^{-(j log2 3 - D_j)}, so A_m/3^m = AS_m/3):
 *   Q1 = D_m - m log2 3            (= -delta^lead; confinement bounds it ABOVE by C)
 *   Q2 = ln(x_0 + A_m/3^m)         (= ln x_m - delta^lead ln2)
 *   Q3 = ln(A_m/(3^m x_0))
 *   Q4 = Q3 + theta_m,  theta_m = D_m ln2 - m ln3 (mod 1, Archimedean phase)
 * We measure, over confined runs: per-step and per-block (L=16,32) drift of each Q, and
 * crucially whether each Q is BOUNDED ABOVE as the run lengthens (max Q vs run length).
 *
 * Also #10: falsify the BLOCK CLUSTER ESCAPE INEQUALITY -- count length-L blocks inside
 * confined runs that are sub-equilibrium (E_{m,L}=sum b - L log2 3 <= 0) with NO floor
 * breach (height does not drop below floor).  If abundant for all L, the inequality is
 * false at the block level (an infinite confined climbing branch is locally consistent).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o cluster_lyapunov cluster_lyapunov.c -lm
 * Usage:   ./cluster_lyapunov [X]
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
static const double LN2=0.6931471805599453, LN3=1.0986122886681098;
#define UF 12.0
#define CC 2.0

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int nth=omp_get_max_threads();
    printf("cluster_lyapunov: X=%llu threads=%d (block drift functionals on confined runs)\n",
        (unsigned long long)X,nth);

    /* per-block drift sums for Q1..Q4 at L=16,32; and max-Q-vs-length bins */
    double dr[4][2]; long drn[2]; memset(dr,0,sizeof dr); memset(drn,0,sizeof drn);
    double posfrac[4][2]; memset(posfrac,0,sizeof posfrac);  /* fraction of blocks with positive drift */
    /* max Q over run, binned by run length (to test boundedness) */
    #define LB 8
    double qmaxsum[4][LB]; long qmaxn[LB]; memset(qmaxsum,0,sizeof qmaxsum); memset(qmaxn,0,sizeof qmaxn);
    /* #10: sub-eq no-floor-breach block counts by L */
    long subeq_nobreach[5], blk_tot[5]; memset(subeq_nobreach,0,sizeof subeq_nobreach); memset(blk_tot,0,sizeof blk_tot);
    int Ls[5]={8,16,32,48,64};

    #pragma omp parallel
    {
        double ldr[4][2]; long ldrn[2]; memset(ldr,0,sizeof ldr); memset(ldrn,0,sizeof ldrn);
        double lpf[4][2]; memset(lpf,0,sizeof lpf);
        double lqm[4][LB]; long lqn[LB]; memset(lqm,0,sizeof lqm); memset(lqn,0,sizeof lqn);
        long lsnb[5],lbt[5]; memset(lsnb,0,sizeof lsnb); memset(lbt,0,sizeof lbt);
        static __thread int b[300000]; static __thread int D[300001]; static __thread double u[300001];
        static __thread double Q[4][300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n+=2){
            u128 x=n; int K=0; double w=0; u[0]=log2((double)n); D[0]=0;
            while(x!=1&&K<300000){u128 t=3*x+1;int bb=0;while((t&1)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=log2((double)n)-w;D[K+1]=D[K]+bb;x=t;K++;}
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            if(best<96)continue;
            int len=best;            /* run [bi,bj) */
            double x0=pow(2.0,u[bi]); double AS=0;   /* AS_m = sum_{j<m} 2^{-(j L3 - (D[bi+j]-D[bi])) } */
            int Dbi=D[bi];
            for(int m=0;m<=len;m++){
                int Dm=D[bi+m]-Dbi;
                double dlead=(double)m*L3 - Dm;       /* delta^lead relative to run start */
                double A3 = AS/3.0;                    /* A_m/3^m */
                double th = (double)Dm*LN2 - (double)m*LN3; th=th-floor(th);
                Q[0][m]= (double)Dm - (double)m*L3;    /* Q1 = D_m - m log2 3 */
                Q[1][m]= log(x0 + A3);                 /* Q2 */
                Q[2][m]= (A3>0)? log(A3/x0) : -50;     /* Q3 */
                Q[3][m]= Q[2][m] + th;                 /* Q4 */
                if(m<len){ double dl=(double)m*L3-Dm; AS += pow(2.0,-dl); }
            }
            /* per-block drift L=16,32 */
            int LL[2]={16,32};
            for(int li=0;li<2;li++){ int L=LL[li];
                for(int m=0;m+L<=len;m++){ ldrn[li]++;
                    for(int q=0;q<4;q++){ double d=Q[q][m+L]-Q[q][m]; ldr[q][li]+=d; if(d>0)lpf[q][li]+=1; }
                }
            }
            /* max Q over run, by length bin */
            int lb=len/40; if(lb>=LB)lb=LB-1; lqn[lb]++;
            for(int q=0;q<4;q++){ double mx=-1e18; for(int m=0;m<=len;m++)if(Q[q][m]>mx)mx=Q[q][m]; lqm[q][lb]+=mx; }
            /* #10: sub-eq no-floor-breach blocks */
            for(int li=0;li<5;li++){ int L=Ls[li];
                for(int m=0;m+L<=len;m++){ lbt[li]++;
                    double E=(double)(D[bi+m+L]-D[bi+m]) - (double)L*L3;   /* sum b - L log2 3 */
                    int breach=0; for(int t=m;t<=m+L;t++) if(u[bi+t]<u[bi]-CC){breach=1;break;}
                    if(E<=0 && !breach) lsnb[li]++;
                }
            }
        }
        #pragma omp critical
        { for(int li=0;li<2;li++){drn[li]+=ldrn[li];for(int q=0;q<4;q++){dr[q][li]+=ldr[q][li];posfrac[q][li]+=lpf[q][li];}}
          for(int lb=0;lb<LB;lb++){qmaxn[lb]+=lqn[lb];for(int q=0;q<4;q++)qmaxsum[q][lb]+=lqm[q][lb];}
          for(int li=0;li<5;li++){subeq_nobreach[li]+=lsnb[li];blk_tot[li]+=lbt[li];} }
    }

    const char*qn[4]={"Q1=D-m log2 3","Q2=ln(x0+A/3^m)","Q3=ln(A/3^m x0)","Q4=Q3+theta"};
    printf("\n== block drift  Q_{m+L}-Q_m  (mean ; fraction>0) ==\n");
    printf("  functional            L=16: mean   frac>0     L=32: mean   frac>0\n");
    for(int q=0;q<4;q++) printf("  %-20s   %+8.4f   %.3f      %+8.4f   %.3f\n",
        qn[q],dr[q][0]/drn[0],posfrac[q][0]/drn[0],dr[q][1]/drn[1],posfrac[q][1]/drn[1]);

    printf("\n== max Q over run vs run length (UNBOUNDED growth => no contradiction-shaped Q) ==\n");
    printf("  run-len bin   N       Q1        Q2        Q3        Q4\n");
    for(int lb=0;lb<LB;lb++){ if(qmaxn[lb]<50)continue;
        printf("   %3d-%3d    %6ld  ",lb*40,lb*40+39,qmaxn[lb]);
        for(int q=0;q<4;q++)printf(" %8.3f",qmaxsum[q][lb]/qmaxn[lb]);
        printf("\n"); }

    printf("\n== #10 block cluster escape inequality: sub-eq (E<=0) blocks with NO floor breach ==\n");
    printf("   L      fraction (abundant for all L => inequality FALSE at block level)\n");
    for(int li=0;li<5;li++) printf("   %2d     %.4f  (%ld of %ld)\n",Ls[li],
        blk_tot[li]?(double)subeq_nobreach[li]/blk_tot[li]:0,subeq_nobreach[li],blk_tot[li]);

    printf("\n  A contradiction needs a Q with POSITIVE block drift AND a finite upper bound. If the\n");
    printf("  drifting Q's (Q2,Q3) have max growing without bound with run length, and Q1 is bounded\n");
    printf("  above but drifts DOWN, then NO contradiction-shaped functional exists in this family --\n");
    printf("  the obstruction is exactly deterministic cluster extinction without a mixing structure.\n");
    return 0;
}
