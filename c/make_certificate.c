/*
 * make_certificate.c — reproducible certificate for the strict critical witnesses (notes_14 #4)
 *
 * Enumerates strict A0=0 critical seeds (odd n>=256 with B(n)>=log2 n, peak>=n^2)
 * over [1,X], dedups by forward-merge family (common peak), and for each records:
 * seed, peak P*, exit value, future-excursion margin amin2, transfer-edge flag.
 * Writes critical_certificate.csv and an FNV-1a hash of the records.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o make_certificate make_certificate.c -lm
 * Usage:   ./make_certificate [X]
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
#define UFLOOR 12.0
#define CAP 100000

typedef struct { uint64_t seed; unsigned __int128 peak; uint64_t exitv; float l2seed,l2peak,amin2; int edge; } wit_t;

static int cmp_seed(const void*a,const void*b){ uint64_t x=((const wit_t*)a)->seed,y=((const wit_t*)b)->seed; return x<y?-1:x>y?1:0; }

int main(int argc,char**argv){
    uint64_t X=(argc>1)?strtoull(argv[1],NULL,10):1000000000ULL;
    int nth=omp_get_max_threads();
    printf("make_certificate: X=%llu threads=%d\n",(unsigned long long)X,nth);
    wit_t **W=malloc(nth*sizeof(wit_t*)); int *nw=calloc(nth,sizeof(int));
    for(int t=0;t<nth;t++)W[t]=malloc(sizeof(wit_t)*CAP);

    #pragma omp parallel
    {
        int tid=omp_get_thread_num();
        static __thread float uu[300001]; static __thread uint64_t fv[300001];
        #pragma omp for schedule(dynamic,200000)
        for(uint64_t n=257;n<=X;n+=2){
            unsigned __int128 x=n; int K=0; double w=0; uu[0]=(float)log2((double)n); fv[0]=n;
            double l2n=uu[0];
            unsigned __int128 peak=n; double bestu=uu[0];
            while(x!=1&&K<300000){unsigned __int128 t=3*x+1;int b=0;while((t&1u)==0){t>>=1;b++;}w+=(double)b-LOG2_3;double uk=log2((double)n)-w;uu[K+1]=(float)uk;
                if(uk>bestu){bestu=uk; peak=t;} x=t; fv[K+1]=(x<=(unsigned __int128)UINT64_MAX)?(uint64_t)x:0; K++;}
            double B=bestu-l2n;
            if(B < l2n) continue;                       /* strict critical: B(n) >= log2 n (peak>=n^2) */
            /* running-min excursion decomposition: amin1 (deepest), amin2 (2nd), exit of deepest */
            double a1=1e18,a2=1e18; uint64_t ex1=0;
            double runmin=uu[0],curmax=uu[0]; int open=0;
            for(int t=1;t<=K;t++){
                if(uu[t]<=runmin){ if(open){ double v=runmin,h=curmax-runmin;
                        if(v>=UFLOOR){ double amin=v-h; if(amin<a1){a2=a1;a1=amin;ex1=fv[t];} else if(amin<a2)a2=amin; } open=0; }
                    runmin=uu[t];curmax=uu[t];
                } else { open=1; if(uu[t]>curmax)curmax=uu[t]; }
            }
            if(open){ double v=runmin,h=curmax-runmin; if(v>=UFLOOR){ double amin=v-h; if(amin<a1){a2=a1;a1=amin;ex1=fv[K];} else if(amin<a2)a2=amin; } }
            if(nw[tid]<CAP){ wit_t*ww=&W[tid][nw[tid]++]; ww->seed=n; ww->peak=peak; ww->exitv=ex1;
                ww->l2seed=(float)l2n; ww->l2peak=(float)bestu; ww->amin2=(float)(a2<1e17?a2:99.0);
                ww->edge=(a2<=0.0)?1:0; }
        }
    }
    /* merge + dedup by peak (forward-merge family: keep min seed) */
    int tot=0; for(int t=0;t<nth;t++)tot+=nw[t];
    wit_t *all=malloc(sizeof(wit_t)*(size_t)(tot+1)); int na=0;
    for(int t=0;t<nth;t++)for(int i=0;i<nw[t];i++)all[na++]=W[t][i];
    qsort(all,na,sizeof(wit_t),cmp_seed);
    /* dedup by peak keeping smallest seed */
    wit_t *fam=malloc(sizeof(wit_t)*(size_t)(na+1)); int nf=0;
    for(int i=0;i<na;i++){ int dup=0; for(int j=0;j<nf;j++) if(fam[j].peak==all[i].peak){dup=1;break;}
        if(!dup) fam[nf++]=all[i]; }

    FILE*f=fopen("critical_certificate.csv","w");
    fprintf(f,"# Strict critical-witness certificate (A0=0): odd seeds n>=256 with peak >= n^2.\n");
    fprintf(f,"# %d individual seeds forming %d forward-merge family(ies).\n",na,nf);
    fprintf(f,"# Columns: seed, log2_seed, peak, log2_peak, amin1(=2log2seed-log2peak), exit_value, amin2_margin, edge\n");
    uint64_t h=1469598103934665603ULL;       /* FNV-1a 64 */
    int edges=0; double minmarg=1e9;
    for(int i=0;i<na;i++){ wit_t*w=&all[i];
        double amin1=2.0*w->l2seed - w->l2peak;
        char pk[40]; { unsigned __int128 p=w->peak; char b[40]; int bi=0; if(p==0)b[bi++]='0'; while(p){b[bi++]='0'+(int)(p%10);p/=10;} for(int k=0;k<bi;k++)pk[k]=b[bi-1-k]; pk[bi]=0; }
        fprintf(f,"%llu,%.5f,%s,%.5f,%.5f,%llu,%.5f,%d\n",
            (unsigned long long)w->seed,w->l2seed,pk,w->l2peak,amin1,(unsigned long long)w->exitv,w->amin2,w->edge);
        edges+=w->edge; if(w->amin2<minmarg)minmarg=w->amin2;
        uint64_t bytes[2]={w->seed,(uint64_t)(w->peak&0xFFFFFFFFFFFFFFFFULL)};
        unsigned char*p=(unsigned char*)bytes; for(int k=0;k<16;k++){h^=p[k];h*=1099511628211ULL;}
    }
    fclose(f);
    printf("\nCERTIFICATE (strict A0=0, peak >= seed^2, height <= %llu):\n",(unsigned long long)X);
    printf("  strict critical seeds: %d  (forward-merge families: %d)\n",na,nf);
    printf("  transfer EDGES (a second excursion with peak>=floor^2): %d  => G_0 %s\n",edges,edges==0?"EDGELESS":"NOT edgeless");
    printf("  min exit margin amin2 over seeds: %.4f\n",minmarg);
    printf("  wrote critical_certificate.csv (%d rows)\n",na);
    printf("  FNV-1a 64 hash of (seed, peak_lo64) records: %016llx\n",(unsigned long long)h);
    for(int t=0;t<nth;t++)free(W[t]); free(W);free(nw);free(all);free(fam);
    return 0;
}
