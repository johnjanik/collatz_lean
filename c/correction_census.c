/*
 * correction_census.c — correction-norm / deficit record census + taxonomy
 *                       (notes_5 priority 1; tests 1, 5, 14)
 *
 * Per orbit: N(n)=sup_k S_k, B(n)=max walk drawdown, and the Lean-path deficit
 *   D_max(n) = max_t def(t),  def(t) = 3 nu3(t) - t = 2 nu3 - nu2.
 * Records per log2(n) bracket; drawdown-block taxonomy by slope theta=D_m/m and
 * valuation composition (#b=1,2,3,>=4); tail histogram of B (-> N via N~6*2^B).
 *
 * Given the height-cost law C(h) ~ h (x_min(deficit h) ~ 2^h), we expect
 *   max_{n<=X} B(n) ~ log2 X,  hence  max N(n) ~ X  (linear, tail ~ C/x).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o correction_census correction_census.c -lm
 * Usage:   ./correction_census [X]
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
#define NB 64
#define BHIST 80

typedef struct { double brN[NB], brB[NB]; long brD[NB]; uint64_t nN[NB]; int Kof[NB];
                 int64_t thetabin[4]; int64_t valcomp[4]; int64_t Bhist[BHIST]; } acc_t;

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    for(int b=0;b<128;b++)g3[b]=3.0*exp2(-(double)b);
    int nth=omp_get_max_threads();
    printf("correction_census: X=%llu threads=%d\n",(unsigned long long)X,nth);
    acc_t *A=calloc(nth,sizeof(acc_t));

    #pragma omp parallel
    {
        acc_t *a=&A[omp_get_thread_num()];
        static __thread int bb[200000];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; int K=0; long nu2=0,nu3=0,Dmax=-1000000;
            while((x&1u)==0){x>>=1;nu2++;}
            /* collect valuations + deficit max */
            while(x!=1 && K<200000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}
                bb[K++]=b; nu2+=b; nu3++; long def=2*nu3-nu2; if(def>Dmax)Dmax=def; x=t;}
            /* walk, N, B, drawdown block */
            double w=0,wmax=-1e18,S=1,Nn=1,B=0;int jmaxcur=0,jmax=0,jmin=0;
            for(int j=0;j<K;j++){int b=bb[j];S=1+g3[b]*S;if(S>Nn)Nn=S;
                w+=(double)b-LOG2_3;if(w>wmax){wmax=w;jmaxcur=j+1;}else{double d=wmax-w;if(d>B){B=d;jmax=jmaxcur;jmin=j+1;}}}
            int br=0;{uint64_t v=n;while(v>>=1)br++;}if(br>=NB)br=NB-1;
            if(Nn>a->brN[br]){a->brN[br]=Nn;a->nN[br]=n;a->Kof[br]=K;}
            if(B>a->brB[br])a->brB[br]=B;
            if(Dmax>a->brD[br])a->brD[br]=Dmax;
            int bi=(int)(B);if(bi<0)bi=0;if(bi>=BHIST)bi=BHIST-1;a->Bhist[bi]++;
            /* drawdown-block taxonomy */
            int m=jmin-jmax; if(m>0){long D=0;int c1=0,c2=0,c3=0,c4=0;
                for(int j=jmax;j<jmin;j++){int b=bb[j];D+=b;if(b==1)c1++;else if(b==2)c2++;else if(b==3)c3++;else c4++;}
                double th=(double)D/m; int tb = th<1.2?0: th<1.4?1: th<LOG2_3?2:3;
                a->thetabin[tb]++; a->valcomp[0]+=c1;a->valcomp[1]+=c2;a->valcomp[2]+=c3;a->valcomp[3]+=c4;}
        }
    }
    /* merge */
    acc_t g; memset(&g,0,sizeof g);
    for(int t=0;t<nth;t++){acc_t*a=&A[t];
        for(int i=0;i<NB;i++){if(a->brN[i]>g.brN[i]){g.brN[i]=a->brN[i];g.nN[i]=a->nN[i];g.Kof[i]=a->Kof[i];}
            if(a->brB[i]>g.brB[i])g.brB[i]=a->brB[i];if(a->brD[i]>g.brD[i])g.brD[i]=a->brD[i];}
        for(int i=0;i<4;i++){g.thetabin[i]+=a->thetabin[i];g.valcomp[i]+=a->valcomp[i];}
        for(int i=0;i<BHIST;i++)g.Bhist[i]+=a->Bhist[i];}

    printf("\n--- records per log2(n) bracket ---\n");
    printf("  bracket  n_record         N(n)        log2N    maxB    D_max\n");
    FILE*f=fopen("correction_census_growth.csv","w");
    fprintf(f,"bracket,n_record,N,log2N,maxB,Dmax\n");
    for(int i=4;i<NB;i++) if(g.brN[i]>0){
        printf("   %3d    %12llu  %12.4g  %6.2f  %6.2f   %ld\n",i,(unsigned long long)g.nN[i],g.brN[i],log2(g.brN[i]),g.brB[i],g.brD[i]);
        fprintf(f,"%d,%llu,%.6g,%.4f,%.4f,%ld\n",i,(unsigned long long)g.nN[i],g.brN[i],log2(g.brN[i]),g.brB[i],g.brD[i]);}
    fclose(f);
    /* growth slopes vs bracket index (= log2 n) */
    double sl[3];
    for(int which=0;which<3;which++){double sx=0,sy=0,sxx=0,sxy=0;int c=0;
        for(int i=20;i<NB;i++){double y;
            if(which==0){if(g.brN[i]<=0)continue;y=log2(g.brN[i]);}
            else if(which==1){if(g.brB[i]<=0)continue;y=g.brB[i];}
            else{if(g.brD[i]<=0)continue;y=(double)g.brD[i];}
            double xx=i;sx+=xx;sy+=y;sxx+=xx*xx;sxy+=xx*y;c++;}
        sl[which]=c>2?(c*sxy-sx*sy)/(c*sxx-sx*sx):0;}
    printf("\n  growth (slope vs log2 n):  log2 N ~ %.3f*log2n,  B ~ %.3f*log2n,  D_max ~ %.3f*log2n\n",
        sl[0],sl[1],sl[2]);
    printf("  (height-cost C(h)~h predicts B ~ log2 n and max N ~ n; tail ~ C/x)\n");

    printf("\n--- drawdown-block taxonomy (theta = D_m/m) ---\n");
    long tt=g.thetabin[0]+g.thetabin[1]+g.thetabin[2]+g.thetabin[3];
    const char*lbl[4]={"[1,1.2)","[1.2,1.4)","[1.4,log2 3)","[log2 3,inf)"};
    for(int i=0;i<4;i++)printf("  theta in %-14s : %.1f%%\n",lbl[i],tt?100.0*g.thetabin[i]/tt:0);
    long vc=g.valcomp[0]+g.valcomp[1]+g.valcomp[2]+g.valcomp[3];
    printf("  drawdown-block valuation composition: b=1: %.1f%%  b=2: %.1f%%  b=3: %.1f%%  b>=4: %.1f%%\n",
        vc?100.0*g.valcomp[0]/vc:0,vc?100.0*g.valcomp[1]/vc:0,vc?100.0*g.valcomp[2]/vc:0,vc?100.0*g.valcomp[3]/vc:0);
    printf("  -> worst correction blocks are sustained LOW valuation (theta < log2 3), not near-relations.\n");
    free(A);
    printf("wrote correction_census_growth.csv\n");
    return 0;
}
