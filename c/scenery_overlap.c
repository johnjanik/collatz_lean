/*
 * scenery_overlap.c -- the Hochman inverse-theorem test (pvt_13)
 *
 * pvt_13's first-priority attack links the high-complexity side back to Baker:
 *   non-equidistribution => scenery ENTROPY/DIMENSION DROP => NEAR-OVERLAP of
 *   valuation cylinders => Baker-controlled structure.
 * The sub-equilibrium scenery has measured entropy-dimension ~0.90 < 1 (a drop of
 * ~0.10).  Hochman's inverse theorem predicts a dimension drop must be ACCOMPANIED by
 * anomalous near-overlaps: distinct valuation words w,w' whose canonical 2-adic
 * residues r_w, r_{w'} agree to unexpectedly high precision v2(r_w - r_{w'}).
 *
 * Canonical residue: a valuation word w of length L with D_w = sum of its valuations
 * pins the realizer x in a residue class mod 2^{D_w+1}; r_w = (any realizer x_t) mod
 * 2^{D_w+1}.  Two DISTINCT words at the same D_w live in disjoint cylinders, so
 * v2(r_w - r_{w'}) <= D_w; generic distinct residues give P(v2=k) ~ 2^{-k}
 * (geometric, mean ~2).  A near-overlap = EXCESS mass at large k (cylinders adjacent
 * at fine scale).  Test: do sub-equilibrium-ascent words show that excess relative to
 * (a) the geometric baseline and (b) a GENERIC-scenery control (blocks from all
 * high-regime positions, no ascent selection)?
 *
 * Also reports the scenery entropy-dimension (H_bits / valuation_bits) per ensemble.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o scenery_overlap scenery_overlap.c -lm
 * Usage:   ./scenery_overlap [X] [L]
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
#define A 7            /* alphabet cap: only blocks with all b in 1..A are kept */
#define LMAX 6

typedef struct { int D; uint64_t res; unsigned char present; } cell;

/* two ensembles indexed by word-code (base A+1=8): S=sub-eq ascents, G=generic */
static cell *Scell, *Gcell;
static long CSZ;

static inline int v2u(uint64_t x){ return x? __builtin_ctzll(x) : 64; }

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):300000000ULL;
    int L=(argc>2)?atoi(argv[2]):LMAX; if(L<3)L=3; if(L>LMAX)L=LMAX;
    int nth=omp_get_max_threads();
    CSZ=1; for(int k=0;k<L;k++)CSZ*=(A+1);
    Scell=calloc(CSZ,sizeof(cell)); Gcell=calloc(CSZ,sizeof(cell));
    printf("scenery_overlap: X=%llu L=%d threads=%d (alphabet 1..%d, codespace=%ld)\n",
        (unsigned long long)X,L,nth,A,CSZ);

    /* entropy-dimension accumulators per ensemble: symbol counts + step counts */
    int64_t sc0[A+2]; memset(sc0,0,sizeof sc0); int64_t gc0[A+2]; memset(gc0,0,sizeof gc0);

    #pragma omp parallel
    {
        int64_t lsc0[A+2]; memset(lsc0,0,sizeof lsc0); int64_t lgc0[A+2]; memset(lgc0,0,sizeof lgc0);
        static __thread int b[300000]; static __thread double u[300001];
        static __thread uint64_t xlo[300001];   /* low bits of x_t */
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=1;n<=X;n++){
            unsigned __int128 x=n; while((x&1u)==0)x>>=1; unsigned __int128 s=x; int K=0; double w=0;
            u[0]=log2((double)s); xlo[0]=(uint64_t)x;
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int bb=0;while((t&1u)==0){t>>=1;bb++;}b[K]=bb;w+=(double)bb-L3;u[K+1]=log2((double)s)-w;x=t;xlo[K+1]=(uint64_t)x;K++;}
            /* maximal sub-equilibrium ascent */
            int best=0,bi=0,bj=0;
            for(int i=0;i<K;i++){if(u[i]<UF)continue;int j=i+1;while(j<=K&&u[j]>=UF&&(u[j]-u[i])>=-CC)j++;if(j-i>best){best=j-i;bi=i;bj=j;}}
            int pk=bi; if(best>=80){ for(int t=bi;t<=bj;t++)if(u[t]>u[pk])pk=t; }
            /* register length-L blocks. S = positions inside a (>=80) sub-eq ascent [bi,pk);
               G = ALL high-regime positions (u>=UF) with a full length-L window. */
            for(int t=0;t+L<=K;t++){
                if(u[t]<UF)continue;
                int ok=1,D=0; long code=0; for(int k=0;k<L;k++){int bk=b[t+k]; if(bk>A){ok=0;break;} D+=bk; code=code*(A+1)+bk;}
                if(!ok)continue; if(D+1>62)continue;
                uint64_t res=xlo[t]&((1ULL<<(D+1))-1);
                /* generic ensemble */
                Gcell[code].D=D; Gcell[code].res=res; Gcell[code].present=1; lgc0[b[t]]++;
                /* sub-eq ensemble: position within a real ascent */
                if(best>=80 && t>=bi && t<pk){ Scell[code].D=D; Scell[code].res=res; Scell[code].present=1; lsc0[b[t]]++; }
            }
        }
        #pragma omp critical
        { for(int i=0;i<=A+1;i++){sc0[i]+=lsc0[i];gc0[i]+=lgc0[i];} }
    }

    /* ---- entropy-dimension per ensemble ---- */
    for(int e=0;e<2;e++){ int64_t*c=e?gc0:sc0; const char*nm=e?"GENERIC":"SUB-EQ ";
        int64_t tot=0; for(int i=0;i<=A+1;i++)tot+=c[i]; if(!tot)continue;
        double H=0,mean=0; for(int i=0;i<=A+1;i++)if(c[i]){double p=(double)c[i]/tot;H-=p*log(p);mean+=(double)i*p;}
        double Hb=H/log(2.0); printf("  %s scenery: H=%.4f bits/step, val=%.4f bits/step, entropy-DIM=%.4f (Haar 1.0)\n",
            nm,Hb,mean,Hb/mean); }

    /* ---- near-overlap census per ensemble ---- */
    /* group present words by D; pairwise v2(res-res') histogram; compare to geometric 2^-k */
    int maxD=0; for(long c=0;c<CSZ;c++){if(Scell[c].present&&Scell[c].D>maxD)maxD=Scell[c].D; if(Gcell[c].present&&Gcell[c].D>maxD)maxD=Gcell[c].D;}
    for(int e=0;e<2;e++){ cell*CC2=e?Gcell:Scell; const char*nm=e?"GENERIC":"SUB-EQ ";
        printf("\n== near-overlap census [%s] ==\n",nm);
        /* aggregate histogram over all D buckets, weighted; also track per-bucket tail excess */
        double hist[70]; memset(hist,0,sizeof hist); double tot=0;
        double tail_emp=0, tail_base=0;   /* mass at v2 >= D-2, vs geometric expectation */
        long npairs_tot=0;
        for(int D=L;D<=maxD;D++){
            /* collect residues of present words with this D */
            static uint64_t buf[400000]; int nb=0;
            for(long c=0;c<CSZ && nb<400000;c++) if(CC2[c].present && CC2[c].D==D) buf[nb++]=CC2[c].res;
            if(nb<8) continue;
            long np=0; double bh[70]; memset(bh,0,sizeof bh);
            /* pairwise (nb is modest per bucket) */
            for(int i=0;i<nb;i++)for(int j=i+1;j<nb;j++){int k=v2u(buf[i]^buf[j]); if(k>D)k=D; bh[k]+=1; np++;}
            if(!np)continue;
            for(int k=0;k<=D&&k<70;k++){hist[k]+=bh[k];}
            /* tail: v2 >= D-2 (cylinders adjacent at fine scale) */
            double te=0; for(int k=(D-2>0?D-2:0);k<=D&&k<70;k++)te+=bh[k];
            tail_emp+=te; tail_base+=np*(pow(2,-(double)(D-2))); /* geometric P(v2>=D-2)~2^{-(D-2)} *roughly* */
            npairs_tot+=np; tot+=np;
        }
        if(tot<1){printf("  (insufficient pairs)\n");continue;}
        printf("  total distinct-word pairs censused: %ld\n",npairs_tot);
        printf("  v2(r_w - r_w')   P(empirical)    geometric 2^-k    ratio\n");
        for(int k=1;k<=14;k++){double pe=hist[k]/tot,pg=pow(2,-(double)k);
            printf("   %2d            %.5f         %.5f        %5.2fx\n",k,pe,pg,pg>0?pe/pg:0);}
        printf("  FINE-SCALE near-overlap mass (v2>=D-2): empirical=%.3e  geometric-baseline=%.3e  excess=%.2fx\n",
            tail_emp/tot, tail_base/tot, tail_base>0?tail_emp/tail_base:0);
    }
    printf("\n  Interpretation: excess>>1 at high k (and v2>=D-2 excess>>1) = ANOMALOUS near-overlaps\n");
    printf("  = the Hochman inverse-theorem signature linking the entropy/dimension drop to Baker\n");
    printf("  near-relations. excess~1 = obstruction is NOT self-similar-overlap-like.\n");
    free(Scell);free(Gcell);
    return 0;
}
