/*
 * dangerous_exact.c — EXACT dangerous transition graph (notes_3 #1,#4,#7)
 *
 * Upgrades dangerous_operator.c from sampled orbits (n<=N) to the EXACT
 * 2-adic-measure graph: enumerate ALL odd residue classes x mod 2^M and iterate
 * the Syracuse map with a precision guard, so every transition is realised by an
 * actual residue class (each of measure 2^{-M}), not merely the trajectories
 * that occur below some N.  Within the precision horizon (cumulative bits
 * consumed <= M) the valuations and winding cell (nu2 mod 3^k, nu3 mod 3^k) are
 * exact.
 *
 * Restricted to the dangerous cells (exact measure-weighted E[v2|cell] < log2 3)
 * we build two operators:
 *   P[c->c'] = measure(c->c')/measure(c)          (Markov survival operator)
 *   W[c->c'] = sum 3*2^{-b} over c->c' / measure(c)  (correction-weighted: the
 *              per-step correction multiplier is 3*2^{-b} = 2^{-(b-log2 3)})
 * and report acyclicity (nilpotence), longest dangerous path, and the spectral
 * radii rho(P_D), rho(W_D).  Boxed question of notes_3: is rho(W_D) < 1?
 *
 * Compile: gcc -O3 -march=native -fopenmp -o dangerous_exact dangerous_exact.c -lm
 * Usage:   ./dangerous_exact [M] [k]      (default M=26, k=5)
 */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>

static const double LOG2_3 = 1.5849625007211561815;
static inline int ipow3(int k){int p=1;while(k--)p*=3;return p;}

typedef struct { uint64_t v2_sum, count; } cell_t;

/* hashmap: key -> (count, weight-sum) */
typedef struct { uint64_t *key; int64_t *cnt; double *w; size_t cap,len; } hmap_t;
static void hm_init(hmap_t*h,size_t c){h->cap=c;h->len=0;h->key=calloc(c,8);h->cnt=calloc(c,8);h->w=calloc(c,sizeof(double));}
static void hm_free(hmap_t*h){free(h->key);free(h->cnt);free(h->w);}
static inline uint64_t mix(uint64_t x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}
static void hm_grow(hmap_t*h);
static void hm_add(hmap_t*h,uint64_t k,int64_t dc,double dw){
    if((h->len+1)*2>h->cap)hm_grow(h);
    uint64_t kk=k+1,m=h->cap-1,i=mix(kk)&m;
    while(h->key[i]){if(h->key[i]==kk){h->cnt[i]+=dc;h->w[i]+=dw;return;}i=(i+1)&m;}
    h->key[i]=kk;h->cnt[i]=dc;h->w[i]=dw;h->len++;
}
static void hm_grow(hmap_t*h){size_t oc=h->cap;uint64_t*ok=h->key;int64_t*oc2=h->cnt;double*ow=h->w;
    h->cap*=2;h->len=0;h->key=calloc(h->cap,8);h->cnt=calloc(h->cap,8);h->w=calloc(h->cap,sizeof(double));
    for(size_t i=0;i<oc;i++)if(ok[i])hm_add(h,ok[i]-1,oc2[i],ow[i]);free(ok);free(oc2);free(ow);}

typedef struct{int n;int64_t*rp;int*col;double*val;}csr_t;
static double survival(const csr_t*A,int*nilp,int*longest){
    int n=A->n;double*u=malloc(n*sizeof(double)),*u2=malloc(n*sizeof(double));
    for(int i=0;i<n;i++)u[i]=1.0;double fprev=n,rho=0;*nilp=0;*longest=0;double rr[256];int nr=0;
    for(int m=1;m<=250;m++){
        #pragma omp parallel for schedule(static)
        for(int i=0;i<n;i++){double s=0;for(int64_t p=A->rp[i];p<A->rp[i+1];p++)s+=A->val[p]*u[A->col[p]];u2[i]=s;}
        double s1=0;for(int i=0;i<n;i++)s1+=u2[i];
        if(s1<=0){*nilp=1;*longest=m-1;break;}
        if(fprev>0&&nr<256)rr[nr++]=s1/fprev;fprev=s1;double*t=u;u=u2;u2=t;
        if(s1<1e-285){*longest=m;break;}
        if(s1>1e285){break;} /* growing: rho>=1 */
    }
    if(nr>=3){int a=nr>8?nr-8:0,c=nr-a;double t[16];for(int i=0;i<c;i++)t[i]=rr[a+i];
        for(int i=0;i<c;i++)for(int j=i+1;j<c;j++)if(t[j]<t[i]){double z=t[i];t[i]=t[j];t[j]=z;}rho=t[c/2];}
    else if(nr>0)rho=rr[nr-1];
    free(u);free(u2);return rho;
}
/* build CSR (val = count/exits  or  wsum/exits) then spectral radius */
static double build_rho(hmap_t*E,int64_t*exits,int D,int weighted,int*nilp,int*longest){
    int64_t*rp=calloc(D+1,8);
    for(size_t p=0;p<E->cap;p++)if(E->key[p]){int i=(E->key[p]-1)/D;rp[i+1]++;}
    for(int i=0;i<D;i++)rp[i+1]+=rp[i];
    int64_t nnz=rp[D];csr_t A;A.n=D;A.rp=rp;A.col=malloc(nnz*sizeof(int));A.val=malloc(nnz*sizeof(double));
    int64_t*fill=calloc(D,8);
    for(size_t p=0;p<E->cap;p++)if(E->key[p]){uint64_t key=E->key[p]-1;int i=key/D,j=key%D;
        int64_t pos=rp[i]+fill[i]++;A.col[pos]=j;
        A.val[pos]=exits[i]?(weighted?E->w[p]/exits[i]:(double)E->cnt[p]/exits[i]):0.0;}
    free(fill);double rho=survival(&A,nilp,longest);free(rp);free(A.col);free(A.val);return rho;
}

int main(int argc,char**argv){
    int M=(argc>1)?atoi(argv[1]):26;
    int k=(argc>2)?atoi(argv[2]):5;
    int scale=ipow3(k);int64_t ncells=(int64_t)scale*scale;int nth=omp_get_max_threads();
    printf("dangerous_exact: enumerate odd x<2^%d=%llu, k=%d scale=%d cells=%lld threads=%d\n",
           M,1ULL<<M,k,scale,(long long)ncells,nth);

    /* pass 1: exact measure-weighted per-cell v2 */
    cell_t**gr=malloc(nth*sizeof(cell_t*));for(int t=0;t<nth;t++)gr[t]=calloc(ncells,sizeof(cell_t));
    #pragma omp parallel
    {cell_t*g=gr[omp_get_thread_num()];
     #pragma omp for schedule(static)
     for(uint64_t x0=1;x0<(1ULL<<M);x0+=2){
        uint64_t x=x0;int nu2=0,nu3=0,cum=0;
        while(1){uint64_t t=3*x+1;int b=__builtin_ctzll(t);if(cum+b+1>M)break;
            int c=(nu2%scale)*scale+(nu3%scale);g[c].v2_sum+=b;g[c].count++;
            cum+=b;nu2+=b;nu3++;x=t>>b;}
     }}
    cell_t*G=calloc(ncells,sizeof(cell_t));
    for(int t=0;t<nth;t++){for(int64_t c=0;c<ncells;c++){G[c].v2_sum+=gr[t][c].v2_sum;G[c].count+=gr[t][c].count;}free(gr[t]);}
    free(gr);
    int*idx=malloc(ncells*sizeof(int));int64_t D=0,occ=0;double gE=0,gc=0;
    for(int64_t c=0;c<ncells;c++){idx[c]=-1;
        if(G[c].count>=64){occ++;gE+=G[c].v2_sum;gc+=G[c].count;double e=(double)G[c].v2_sum/G[c].count;if(e<LOG2_3)idx[c]=D++;}}
    printf("  occupied=%lld dangerous=%lld (%.3f%%)  global E[v2]=%.4f\n",
           (long long)occ,(long long)D,occ?100.0*D/occ:0,gc?gE/gc:0);
    if(D==0){printf("  no dangerous cells at this (M,k).\n");return 0;}
    if(D>300000){printf("  D too large.\n");return 0;}

    /* pass 2: exact dangerous edges (count + correction weight 3*2^{-b}) */
    int64_t**ex_t=malloc(nth*sizeof(int64_t*));hmap_t*ed_t=malloc(nth*sizeof(hmap_t));
    for(int t=0;t<nth;t++){ex_t[t]=calloc(D,8);hm_init(&ed_t[t],1<<16);}
    #pragma omp parallel
    {int tid=omp_get_thread_num();int64_t*ex=ex_t[tid];hmap_t*ed=&ed_t[tid];
     #pragma omp for schedule(static)
     for(uint64_t x0=1;x0<(1ULL<<M);x0+=2){
        uint64_t x=x0;int nu2=0,nu3=0,cum=0;
        int cur=idx[0];                         /* cell (nu2=0,nu3=0) */
        while(1){uint64_t t=3*x+1;int b=__builtin_ctzll(t);if(cum+b+1>M)break;
            /* step leaving cell `cur` with valuation b */
            cum+=b;nu2+=b;nu3++;x=t>>b;
            int nc=(nu2%scale)*scale+(nu3%scale);int next=idx[nc];
            if(cur>=0){ex[cur]++;if(next>=0)hm_add(ed,(uint64_t)cur*D+next,1,3.0*exp2(-(double)b));}
            cur=next;}
     }}
    int64_t*exits=calloc(D,8);for(int t=0;t<nth;t++){for(int64_t i=0;i<D;i++)exits[i]+=ex_t[t][i];free(ex_t[t]);}free(ex_t);
    hmap_t E;hm_init(&E,1<<20);int64_t dd=0;double ddw=0;
    for(int t=0;t<nth;t++){hmap_t*h=&ed_t[t];for(size_t i=0;i<h->cap;i++)if(h->key[i]){hm_add(&E,h->key[i]-1,h->cnt[i],h->w[i]);dd+=h->cnt[i];ddw+=h->w[i];}hm_free(h);}
    free(ed_t);
    int64_t exT=0;for(int64_t i=0;i<D;i++)exT+=exits[i];
    double maxrow=0,maxroww=0;
    /* row sums */
    {double*rs=calloc(D,sizeof(double)),*rw=calloc(D,sizeof(double));
     for(size_t p=0;p<E.cap;p++)if(E.key[p]){int i=(E.key[p]-1)/D;if(exits[i]){rs[i]+=(double)E.cnt[p]/exits[i];rw[i]+=E.w[p]/exits[i];}}
     for(int i=0;i<D;i++){if(rs[i]>maxrow)maxrow=rs[i];if(rw[i]>maxroww)maxroww=rw[i];}free(rs);free(rw);}

    int64_t nedges=E.len;
    int nilpP,lpP,nilpW,lpW;
    double rhoP=build_rho(&E,exits,D,0,&nilpP,&lpP);
    double rhoW=build_rho(&E,exits,D,1,&nilpW,&lpW);
    hm_free(&E);

    printf("  exact D->D edges(distinct)=%lld  exits=%lld\n",(long long)nedges,(long long)exT);
    printf("  mean P(D|D)=%.4f  max row sum P=%.4f  max row sum W=%.4f\n",
           exT?(double)dd/exT:0,maxrow,maxroww);
    printf("  UNWEIGHTED: rho(P_D)=%.5f  nilpotent=%s  longest_path=%d\n",rhoP,nilpP?"YES":"no",lpP);
    printf("  WEIGHTED  : rho(W_D)=%.5f  nilpotent=%s  longest_path=%d   [boxed Q: rho(W_D)%s1]\n",
           rhoW,nilpW?"YES":"no",lpW, rhoW<1?"<":">=");

    FILE*f=fopen("dangerous_exact_spectrum.csv","a");fseek(f,0,SEEK_END);
    if(ftell(f)==0)fprintf(f,"M,k,scale,occupied,dangerous,meanPDD,maxrowP,maxrowW,rhoP,nilpP,lpP,rhoW,nilpW,lpW\n");
    fprintf(f,"%d,%d,%d,%lld,%lld,%.5f,%.5f,%.5f,%.5f,%d,%d,%.5f,%d,%d\n",
        M,k,scale,(long long)occ,(long long)D,exT?(double)dd/exT:0,maxrow,maxroww,rhoP,nilpP,lpP,rhoW,nilpW,lpW);
    fclose(f);
    printf("  wrote dangerous_exact_spectrum.csv (appended)\n");
    free(G);free(idx);free(exits);
    return 0;
}
