/*
 * dangerous_operator.c — Spectral radius of the dangerous-cell transition operator
 *
 * Implements direction #3 of notes_1.md: model dangerous-cell hopping on the
 * Syracuse (nu2, nu3)-torus mod 3^k as a finite directed graph and estimate the
 * spectral radius rho(A_{D,k}) of the transition operator restricted to the
 * dangerous set. Subcritical (rho < 1) means consecutive-dangerous runs die
 * exponentially: P(stay dangerous for m steps) ~ rho^m.
 *
 * Cell definition (matches v2_danger.c): at each odd step the trajectory sits
 * in cell (nu2 mod 3^k, nu3 mod 3^k); a cell is DANGEROUS if its visit-averaged
 * E[v2(3x+1)] < log2(3) (below the drift-equilibrium valuation).
 *
 * Two passes:
 *   Pass 1: accumulate per-cell (sum v2, count) -> danger map (E[v2] < log2 3).
 *   Pass 2: accumulate, among consecutive odd-step transitions c -> c',
 *           exits[c] (c dangerous, c' anywhere) and edge(c,c') (both dangerous).
 *   Build A[i][j] = edge(i,j) / exits(i)   (row-substochastic, restricted to D).
 *   Power-iterate -> rho(A_{D,k}) and the Perron (dangerous-core) eigenvector.
 *
 * Output:
 *   dangerous_operator_spectrum.csv   one row per scale k
 *   dangerous_operator_core_k<k>.csv  top dangerous-core cells (eigenvector)
 *
 * Compile: gcc -O3 -march=native -fopenmp -o dangerous_operator dangerous_operator.c -lm
 * Usage:   ./dangerous_operator [N] [k]      (default N=10^7, k=5)
 */

#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
#include <omp.h>

static const double LOG2_3 = 1.5849625007211561815;
#define MIN_VISITS 8           /* a cell must have >= this many visits to classify */

static struct timespec _ts;
static void tic(void){ clock_gettime(CLOCK_MONOTONIC,&_ts); }
static double toc(void){ struct timespec n; clock_gettime(CLOCK_MONOTONIC,&n);
    return (n.tv_sec-_ts.tv_sec)+1e-9*(n.tv_nsec-_ts.tv_nsec); }

typedef struct { uint64_t v2_sum; uint64_t count; } cell_t;

/* ---------- open-addressing hash map: uint64 key -> int64 count ---------- */
typedef struct { uint64_t *key; int64_t *val; size_t cap, len; } hmap_t;
static void hm_init(hmap_t *h, size_t cap0){
    h->cap = cap0; h->len = 0;
    h->key = calloc(h->cap, sizeof(uint64_t));   /* key 0 = empty (we offset keys by +1) */
    h->val = calloc(h->cap, sizeof(int64_t));
}
static void hm_free(hmap_t *h){ free(h->key); free(h->val); h->key=NULL; h->val=NULL; }
static inline uint64_t hm_mix(uint64_t x){ x^=x>>33; x*=0xff51afd7ed558ccdULL; x^=x>>33;
    x*=0xc4ceb9fe1a85ec53ULL; x^=x>>33; return x; }
static void hm_grow(hmap_t *h);
static void hm_add(hmap_t *h, uint64_t k, int64_t d){
    if ((h->len+1)*2 > h->cap) hm_grow(h);
    uint64_t kk = k+1;                  /* offset so 0 means empty */
    size_t m = h->cap-1, i = hm_mix(kk) & m;
    while (h->key[i]){ if (h->key[i]==kk){ h->val[i]+=d; return; } i=(i+1)&m; }
    h->key[i]=kk; h->val[i]=d; h->len++;
}
static void hm_grow(hmap_t *h){
    size_t oc=h->cap; uint64_t *ok=h->key; int64_t *ov=h->val;
    h->cap*=2; h->len=0; h->key=calloc(h->cap,sizeof(uint64_t)); h->val=calloc(h->cap,sizeof(int64_t));
    for(size_t i=0;i<oc;i++) if(ok[i]) hm_add(h, ok[i]-1, ov[i]);
    free(ok); free(ov);
}

/* ---------- CSR sparse matrix ---------- */
typedef struct { int n; int64_t *rowptr; int *col; double *val; } csr_t;

/* Survival analysis of nonneg substochastic CSR matrix A.
 * f(m) = || A^m 1 ||_1 = total weight of length-m dangerous paths
 *      = expected mass of orbits whose next m steps are all dangerous.
 * The decay ratio f(m+1)/f(m) -> rho(A) (the dangerous-run survival rate).
 * If A is nilpotent (acyclic dangerous graph), f(m) reaches 0 at the longest
 * path length: dangerous runs are combinatorially BOUNDED. We return the
 * geometric-region decay ratio as rho_est, set *nilpotent and *longest, write
 * the survival sequence, and return an approximate Perron vector in evec. */
static double survival_decay(const csr_t *A, double *evec, int *nilpotent,
                             int *longest, FILE *fsurv){
    int n = A->n;
    double *u = malloc(n*sizeof(double)), *u2 = malloc(n*sizeof(double));
    for(int i=0;i<n;i++) u[i]=1.0;
    double f0=(double)n, fprev=f0;
    double rho=0; int last_m=0; *nilpotent=0; *longest=0;
    double ratios[200]; int nr=0;
    for(int m=1;m<=180;m++){
        #pragma omp parallel for schedule(static)
        for(int i=0;i<n;i++){
            double s=0; for(int64_t p=A->rowptr[i]; p<A->rowptr[i+1]; p++) s+=A->val[p]*u[A->col[p]];
            u2[i]=s;
        }
        double s1=0; for(int i=0;i<n;i++) s1+=u2[i];
        if(fsurv) fprintf(fsurv,"%d,%.10e,%.10e,%.6f\n", m, s1, s1/f0, fprev>0? s1/fprev:0.0);
        if(s1<=0.0){ *nilpotent=1; *longest=m-1; break; }
        double r = fprev>0? s1/fprev : 0.0; ratios[nr<200?nr++:199]=r;
        last_m=m; fprev=s1;
        double *tmp=u; u=u2; u2=tmp;
        if(s1 < 1e-280) { *longest=m; break; }
    }
    /* rho_est = median of the last few ratios in the geometric region */
    if(nr>=3){
        int a = nr>8? nr-8:0, cnt=nr-a; double tmp[16];
        for(int i=0;i<cnt;i++) tmp[i]=ratios[a+i];
        for(int i=0;i<cnt;i++) for(int j=i+1;j<cnt;j++) if(tmp[j]<tmp[i]){double t=tmp[i];tmp[i]=tmp[j];tmp[j]=t;}
        rho = tmp[cnt/2];
    } else if(nr>0) rho=ratios[nr-1];
    if(evec){ double nrm=0; for(int i=0;i<n;i++) nrm+=u[i]*u[i]; nrm=sqrt(nrm); if(nrm<=0)nrm=1;
              for(int i=0;i<n;i++) evec[i]=u[i]/nrm; }
    (void)last_m;
    free(u); free(u2);
    return rho;
}

static inline int ipow3(int k){ int p=1; while(k--) p*=3; return p; }

int main(int argc, char **argv){
    uint64_t N = (argc>1)? strtoull(argv[1],NULL,10) : 10000000ULL;
    int k      = (argc>2)? atoi(argv[2]) : 5;
    int min_visits = (argc>3)? atoi(argv[3]) : 30;
    int scale  = ipow3(k);
    int64_t ncells = (int64_t)scale*scale;
    int nthreads = omp_get_max_threads();
    printf("dangerous_operator: N=%llu  k=%d  scale=3^%d=%d  cells=%lld  threads=%d\n",
           (unsigned long long)N, k, k, scale, (long long)ncells, nthreads);

    /* ---------------- Pass 1: per-cell v2 statistics (per-thread grids) ------- */
    tic();
    cell_t **gr = malloc(nthreads*sizeof(cell_t*));
    for(int t=0;t<nthreads;t++) gr[t] = calloc(ncells, sizeof(cell_t));

    #pragma omp parallel
    {
        int tid=omp_get_thread_num(); cell_t *g=gr[tid];
        #pragma omp for schedule(static)
        for(uint64_t n=1;n<=N;n++){
            unsigned __int128 x=n; uint64_t nu2=0, nu3=0;
            while((x&1u)==0){ x>>=1; nu2++; }
            while(x!=1){
                int r2=nu2%scale, r3=nu3%scale; int64_t c=(int64_t)r2*scale+r3;
                x=3u*x+1u; int b=0; while((x&1u)==0){ x>>=1; b++; }
                g[c].v2_sum += (uint64_t)b; g[c].count += 1;
                nu2+=b; nu3+=1;
                if(nu3>200000) break;
            }
        }
    }
    /* merge per-thread grids */
    cell_t *G = calloc(ncells,sizeof(cell_t));
    for(int t=0;t<nthreads;t++){
        cell_t *g=gr[t];
        for(int64_t c=0;c<ncells;c++){ G[c].v2_sum+=g[c].v2_sum; G[c].count+=g[c].count; }
        free(gr[t]);
    }
    free(gr);

    /* danger map + index */
    int *idx = malloc(ncells*sizeof(int));
    int64_t D=0, occupied=0; double sum_v2=0; uint64_t tot_visits=0;
    for(int64_t c=0;c<ncells;c++){
        idx[c]=-1;
        if(G[c].count>=(uint64_t)min_visits){
            occupied++;
            double e=(double)G[c].v2_sum/(double)G[c].count;
            sum_v2 += (double)G[c].v2_sum; tot_visits += G[c].count;
            if(e < LOG2_3) idx[c]=(int)D++;
        }
    }
    double pass1=toc();
    printf("  pass1 %.2fs: occupied=%lld dangerous=%lld (%.3f%%) globalE[v2]=%.4f\n",
           pass1,(long long)occupied,(long long)D,100.0*D/(occupied?occupied:1),
           tot_visits? sum_v2/tot_visits : 0.0);
    if(D==0){ printf("  no dangerous cells at k=%d; nothing to do.\n",k); return 0; }

    /* map dangerous cell index -> (r2,r3) for reporting */
    int *cell_r2=malloc(D*sizeof(int)), *cell_r3=malloc(D*sizeof(int));
    for(int64_t c=0;c<ncells;c++) if(idx[c]>=0){ cell_r2[idx[c]]=c/scale; cell_r3[idx[c]]=c%scale; }

    /* ---------------- Pass 2: dangerous edges + exits ------------------------ */
    tic();
    int64_t **exits_t = malloc(nthreads*sizeof(int64_t*));
    hmap_t *edges_t   = malloc(nthreads*sizeof(hmap_t));
    for(int t=0;t<nthreads;t++){ exits_t[t]=calloc(D,sizeof(int64_t)); hm_init(&edges_t[t], 1<<16); }

    #pragma omp parallel
    {
        int tid=omp_get_thread_num(); int64_t *ex=exits_t[tid]; hmap_t *ed=&edges_t[tid];
        #pragma omp for schedule(static)
        for(uint64_t n=1;n<=N;n++){
            unsigned __int128 x=n; uint64_t nu2=0, nu3=0;
            while((x&1u)==0){ x>>=1; nu2++; }
            int prev=-1;
            while(x!=1){
                int r2=nu2%scale, r3=nu3%scale; int64_t c=(int64_t)r2*scale+r3;
                int cur=idx[c];                      /* dangerous index or -1 */
                if(prev>=0){ ex[prev]++; if(cur>=0) hm_add(ed, (uint64_t)prev*(uint64_t)D+(uint64_t)cur, 1); }
                /* advance */
                x=3u*x+1u; int b=0; while((x&1u)==0){ x>>=1; b++; }
                nu2+=b; nu3+=1; prev=cur;
                if(nu3>200000) break;
            }
        }
    }
    /* merge exits */
    int64_t *exits=calloc(D,sizeof(int64_t));
    for(int t=0;t<nthreads;t++){ for(int64_t i=0;i<D;i++) exits[i]+=exits_t[t][i]; free(exits_t[t]); }
    free(exits_t);
    /* merge edges into one map */
    hmap_t E; hm_init(&E, 1<<20);
    int64_t dd_total=0;
    for(int t=0;t<nthreads;t++){
        hmap_t *h=&edges_t[t];
        for(size_t i=0;i<h->cap;i++) if(h->key[i]){ hm_add(&E, h->key[i]-1, h->val[i]); dd_total+=h->val[i]; }
        hm_free(h);
    }
    free(edges_t);
    int64_t exits_total=0; for(int64_t i=0;i<D;i++) exits_total+=exits[i];
    double pass2=toc();

    /* ---------------- build CSR A[i][j] = edge(i,j)/exits(i) ------------------ */
    int64_t nnz = E.len;
    int64_t *rowcnt=calloc(D+1,sizeof(int64_t));
    for(size_t p=0;p<E.cap;p++) if(E.key[p]){ uint64_t key=E.key[p]-1; int i=key/D; rowcnt[i+1]++; }
    for(int64_t i=0;i<D;i++) rowcnt[i+1]+=rowcnt[i];
    csr_t A; A.n=D; A.rowptr=rowcnt; A.col=malloc(nnz*sizeof(int)); A.val=malloc(nnz*sizeof(double));
    int64_t *fill=calloc(D,sizeof(int64_t));
    for(size_t p=0;p<E.cap;p++) if(E.key[p]){
        uint64_t key=E.key[p]-1; int i=key/D, j=key%D; int64_t cnt=E.val[p];
        int64_t pos=A.rowptr[i]+fill[i]++; A.col[pos]=j;
        A.val[pos]= exits[i]? (double)cnt/(double)exits[i] : 0.0;
    }
    free(fill); hm_free(&E);

    /* max row sum (an upper bound on rho) and mean P(D|D) */
    double maxrowsum=0; for(int i=0;i<D;i++){ double s=0; for(int64_t p=A.rowptr[i];p<A.rowptr[i+1];p++) s+=A.val[p]; if(s>maxrowsum)maxrowsum=s; }
    double mean_pdd = exits_total? (double)dd_total/(double)exits_total : 0.0;

    /* ---------------- survival decay / spectral radius ----------------------- */
    char sfn[128]; snprintf(sfn,sizeof(sfn),"dangerous_operator_survival_k%d.csv",k);
    FILE *fs=fopen(sfn,"w"); fprintf(fs,"m,survival_mass,survival_frac,ratio\n");
    double *evec=malloc(D*sizeof(double));
    int nilpotent=0, longest=0;
    double rho = survival_decay(&A, evec, &nilpotent, &longest, fs);
    fclose(fs);

    printf("  pass2 %.2fs: D->D edges(distinct)=%lld  D->any exits=%lld\n",
           pass2,(long long)nnz,(long long)exits_total);
    printf("  mean P(D|D)=%.4f  max row sum=%.4f\n", mean_pdd, maxrowsum);
    printf("  rho(A_{D,%d}) = %.6f   nilpotent=%s longest_dangerous_path=%d   [%s]\n",
           k, rho, nilpotent?"yes":"no", longest, rho<1.0? "SUBCRITICAL":"NOT subcritical");

    /* ---------------- output ------------------------------------------------- */
    /* append a row to spectrum CSV */
    FILE *f=fopen("dangerous_operator_spectrum.csv","a");
    fseek(f,0,SEEK_END);
    if(ftell(f)==0) fprintf(f,"k,scale,N,min_visits,occupied,dangerous,danger_frac,globalE_v2,mean_PDD,max_rowsum,rho,nilpotent,longest_path,subcritical\n");
    fprintf(f,"%d,%d,%llu,%d,%lld,%lld,%.6f,%.5f,%.6f,%.6f,%.6f,%d,%d,%d\n",
            k,scale,(unsigned long long)N,min_visits,(long long)occupied,(long long)D,
            (double)D/(occupied?occupied:1), tot_visits? sum_v2/tot_visits:0.0,
            mean_pdd,maxrowsum,rho, nilpotent, longest, rho<1.0?1:0);
    fclose(f);

    /* dangerous core: top cells by eigenvector weight */
    int *ord=malloc(D*sizeof(int)); for(int i=0;i<D;i++) ord[i]=i;
    /* partial selection sort top 60 */
    int top = D<60? (int)D:60;
    for(int a=0;a<top;a++){ int bi=a; for(int b2=a+1;b2<D;b2++) if(evec[ord[b2]]>evec[ord[bi]]) bi=b2; int tmp=ord[a]; ord[a]=ord[bi]; ord[bi]=tmp; }
    char fn[128]; snprintf(fn,sizeof(fn),"dangerous_operator_core_k%d.csv",k);
    f=fopen(fn,"w");
    fprintf(f,"rank,r2,r3,evec_weight,exits,r3_over_r2,dist_to_log2_3\n");
    for(int a=0;a<top;a++){ int i=ord[a];
        double ratio = cell_r2[i]? (double)cell_r3[i]/(double)cell_r2[i] : 0.0;
        /* torus distance of (r2,r3) from line r3 = log2(3)*r2 (mod scale) */
        double d = fabs((double)cell_r3[i]-LOG2_3*(double)cell_r2[i]);
        d = fmod(d, (double)scale); if(d> scale/2.0) d = scale-d;
        fprintf(f,"%d,%d,%d,%.6g,%lld,%.5f,%.4f\n",a+1,cell_r2[i],cell_r3[i],evec[i],(long long)exits[i],ratio,d);
    }
    fclose(f);
    printf("  wrote dangerous_operator_spectrum.csv (appended) and %s\n", fn);

    free(G); free(idx); free(cell_r2); free(cell_r3); free(exits); free(evec); free(ord);
    free(A.rowptr); free(A.col); free(A.val);
    return 0;
}
