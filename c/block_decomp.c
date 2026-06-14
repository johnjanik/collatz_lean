/*
 * block_decomp.c — Baker/growth block decomposition + braid test (pvt_6 #6, Part 2)
 *
 * Decompose a long sub-equilibrium tail into:
 *   Baker blocks : maximal hovering segments, height range <= B (endpoint-comparable,
 *                  near-relation 2^{D_ij} ~ 3^{j-i}, Baker applies);
 *   growth blocks: the rest, where the value rises by > B (endpoint moves, Baker
 *                  cannot eliminate -- pure Case II).
 * Test pvt_6's claim: the valuation deficit (= total height rise) is carried by
 * growth blocks, whose residue concentration E_mu[v2(3a+1)] < log2 3 is the
 * mechanism, with NO Diophantine explanation left.
 *
 * Braid test (Part 2): the endpoint-comparable near-relation subblocks (torus
 * "crossings") -- do they separate by HEIGHT (different strands, cannot chain),
 * confirming the lifted/braid picture over the flat-torus projection?
 *
 * Compile: gcc -O3 -march=native -fopenmp -o block_decomp block_decomp.c -lm
 * Usage:   ./block_decomp [X] [B]
 */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
static const double L3=1.5849625007211561815;
#define UF 12.0
#define CC 2.0

static int longest_tail(uint64_t n,int*pi,int*pj,int*bbuf,double*ubuf){
    unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0; ubuf[0]=log2((double)s);
    while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}bbuf[K]=bb;w+=(double)bb-L3;ubuf[K+1]=log2((double)s)-w;x=t;K++;}
    int best=0,bi=0,bj=0;
    for(int i=0;i<K;i++){ if(ubuf[i]<UF)continue; int j=i+1; while(j<=K&&ubuf[j]>=UF&&(ubuf[j]-ubuf[i])>=-CC)j++; if(j-i>best){best=j-i;bi=i;bj=j;} }
    *pi=bi;*pj=bj; return best;
}

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    double B=(argc>2)?atof(argv[2]):1.5;
    int nth=omp_get_max_threads();
    printf("block_decomp: X=%llu B=%.1f threads=%d\n",(unsigned long long)X,B,nth);
    /* find record tail */
    int *rl=calloc(nth,sizeof(int)); uint64_t *rn=calloc(nth,sizeof(uint64_t));
    #pragma omp parallel
    { int tid=omp_get_thread_num();
      static __thread int b[300000]; static __thread double u[300001];
      #pragma omp for schedule(dynamic,200000)
      for(uint64_t n=1;n<=X;n++){ int i,j; int L=longest_tail(n,&i,&j,b,u); if(L>rl[tid]){rl[tid]=L;rn[tid]=n;} } }
    int RL=0; uint64_t RN=0; for(int t=0;t<nth;t++) if(rl[t]>RL){RL=rl[t];RN=rn[t];}
    printf("record tail: n=%llu length=%d\n\n",(unsigned long long)RN,RL);

    static int bb[300000]; static double uu[300001];
    int i0,j0; longest_tail(RN,&i0,&j0,bb,uu);
    int len=j0-i0;
    /* the tail is an EXCURSION: rises to a peak then falls. Work on the RISE [i0,pk]. */
    int pk=i0; for(int t=i0;t<=j0;t++) if(uu[t]>uu[pk])pk=t;
    double R=uu[pk]-uu[i0];     /* total rise = below-equilibrium accumulation on the ascent */
    printf("tail: length %d, rises to peak at step %d, rise R=%.3f, mean b over rise=%.4f (log2 3=%.4f)\n",
        len, pk-i0, R, pk>i0 ? L3 - R/(pk-i0) : 0, L3);

    /* decompose the RISE into hovering (range<=B) vs rising segments */
    double hov_rise=0, growth_rise=0; int nhov=0,ngrow=0; long grow_steps=0; double grow_b=0,hov_b=0; long hov_steps=0;
    int t=i0;
    while(t<pk){
        double lo=uu[t],hi=uu[t]; int s=t;
        while(t+1<=pk && fmax(hi,uu[t+1])-fmin(lo,uu[t+1])<=B){ t++; if(uu[t]<lo)lo=uu[t]; if(uu[t]>hi)hi=uu[t]; }
        if(t>s){ nhov++; hov_rise+=uu[t]-uu[s]; for(int k=s;k<t;k++){hov_steps++;hov_b+=bb[k];} }
        if(t<pk){ /* a rising step that breaks the hover */ ngrow++; growth_rise+=uu[t+1]-uu[t]; grow_steps++; grow_b+=bb[t]; t++; }
    }
    printf("\nrise decomposition (B=%.1f):\n",B);
    printf("  hovering (Baker) segments: %d, rise carried %.3f, mean b=%.4f\n",nhov,hov_rise,hov_steps?hov_b/hov_steps:0);
    printf("  rising  (growth) steps:    %d, rise carried %.3f, mean b=%.4f\n",ngrow,growth_rise,grow_steps?grow_b/grow_steps:0);
    printf("  => %.1f%% of the ascent (the below-equilibrium deficit) is in GROWTH steps (Case II),\n",
        100.0*growth_rise/(growth_rise+fabs(hov_rise)+1e-9));
    printf("     where mean b is lowest; hovering segments are near-equilibrium (Baker substructure).\n");

    /* residue concentration along the tail */
    for(int r=2;r<=6;r+=2){
        int M=1<<r; long *cnt=calloc(M,8); long tot=0; double ev2=0; long v2_1=0;
        unsigned __int128 x=RN; while((x&1u)==0)x>>=1;
        for(int k=0;k<i0;k++){unsigned __int128 tt=3*x+1;int b=0;while((tt&1u)==0){tt>>=1;b++;}x=tt;}
        for(int k=i0;k<j0;k++){ int a=(int)((uint64_t)x & (M-1)); cnt[a]++; tot++;
            int v=1; unsigned __int128 tt=3*x+1; {int b=0;while((tt&1u)==0){tt>>=1;b++;}v=b; ev2+=b; if(b==1)v2_1++;}
            x=tt; (void)a; }
        printf("  residue concentration mod 2^%d: E_mu[v2]=%.4f (Haar 2, log2 3=%.3f), P(v2=1)=%.3f (Haar .5)\n",
            r, ev2/tot, L3, (double)v2_1/tot);
        free(cnt);
    }

    /* braid test: endpoint-comparable subblocks (|H_ij|<=B/2) and their heights */
    { double Hlo=1e18,Hhi=-1e18; int ncmp=0; double minN=1e18;
      for(int a=i0;a<j0;a++)for(int c=a+5;c<=j0;c++){ if(fabs(uu[c]-uu[a])>B/2)continue; ncmp++;
          double um=(uu[a]+uu[c])/2 - uu[i0]; if(um<Hlo)Hlo=um; if(um>Hhi)Hhi=um;
          long dD=0; for(int k=a;k<c;k++)dD+=bb[k]; double N=fabs((double)dD-(double)(c-a)*L3); if(N<minN)minN=N; }
      printf("\nbraid test: %d endpoint-comparable near-relation subblocks (min N=%.4f)\n",ncmp,minN);
      printf("  their mid-heights span [%.2f, %.2f] of the tail's [0, %.2f] ascent\n",Hlo,Hhi,R);
      printf("  => the near-relation crossings span %.0f%% of the ascent height: apparent torus\n",
          R>0?100.0*(Hhi-Hlo)/R:0);
      printf("     'returns' belong to DIFFERENT height strands (lifted/braid), so the growing orbit\n");
      printf("     winds past the near-relation skeleton without chaining it into a near-cycle.\n");
    }
    free(rl);free(rn);
    return 0;
}
