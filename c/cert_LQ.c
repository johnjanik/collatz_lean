/*
 * cert_LQ.c -- L-independent finite certificate (C_Q, Delta_Q, M_Q) for Step C (sre_critique9)
 *
 * Critique 9: upgrade "verified for L=21..48" to a FINITE SYMBOLIC CERTIFICATE INDEPENDENT OF L,
 * via a Wielandt(1950)-style trajectory. The certificate graph C_Q depends only on Q, m0, B_Q,
 * and the admissible inverse blocks -- NOT on L. The cocycle correction is residue-blind, so the
 * residue graph is L-independent; the floor at z=L is invisible to a fixed bulk window (QSD tail).
 *
 * This tool builds the L-INDEPENDENT residue m0-block graph (from the congruences, all 3-adic
 * lifts -- the structural adjacency, not a peak's tree), and outputs the certificate:
 *   N = |C_Q|                 (size of the primitive recurrent component = non-leaf residues)
 *   strongly connected?       (irreducible)
 *   period                    (=1 => aperiodic => primitive)
 *   M_Q = (N-1)^2 + 1         (Wielandt exponent: uniform accessibility length, depends on Q only)
 *   rho_chi, kappa = 1-rho_chi(non-coboundary gap on C_Q -> every nontrivial char killed)
 * Leaves x==0 mod3 are sinks (excluded from C_Q). No annealed p_b, no L, no peak.
 *
 * Compile: gcc -O3 -march=native -o cert_LQ cert_LQ.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static long ipow(long b,int e){long r=1;for(int i=0;i<e;i++)r*=b;return r;}
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}

static int Q,m0; static double *R; static char *adj;

/* recurse m0-block from integer lift y, accumulate residue adjacency a->(y mod Q) */
static void blocks(u128 y,int depth,long a){
    if(depth==m0){ long ap=(long)(y%Q); R[a*Q+ap]+=1.0; adj[a*Q+ap]=1; return; }
    for(int b=1;b<=8;b++){ u128 t=((u128)1<<b)*y; if((unsigned)(t%3)!=1u)continue; u128 x=(t-1)/3;
        if((x&1)==0)continue; blocks(x,depth+1,a); }
}
static double n2(double*f,int n){double s=0;for(int i=0;i<n;i++)s+=f[i]*f[i];return sqrt(s);}

int main(void){
    /* wide grid Q=2^r 3^s to test certificate uniformity across all Q (capped so Q^3 is fast) */
    struct{int r,s;long Q;} C[64]; int nc=0;
    for(int r=1;r<=8;r++) for(int s=0;s<=3;s++){
        long q=1; for(int i=0;i<r;i++)q*=2; for(int i=0;i<s;i++)q*=3;
        if(q>500) continue;            /* keep Floyd-Warshall O(Q^3) fast */
        C[nc].r=r; C[nc].s=s; C[nc].Q=q; nc++;
    }
    C[nc].r=0; C[nc].s=1; C[nc].Q=3; nc++;   /* include pure Q=3 */
    m0=2;
    printf("cert_LQ: L-independent finite certificate for Step C (Wielandt trajectory, critique 9)\n");
    printf("  Q    |C_Q|  strongConn  period  M_Q=(N-1)^2+1  kappa  #ntSCC  leafSinks  uniqueRecurrent\n");
    FILE*cf=fopen("cert_LQ.txt","w");
    fprintf(cf,"# L-independent Step C certificates (cert_LQ.c), m0=%d\n",m0);
    for(int ci=0;ci<nc;ci++){
        Q=C[ci].Q; int r=C[ci].r,s=C[ci].s; long Mlift=ipow(2,r)*ipow(3,s+m0);
        R=calloc((size_t)Q*Q,sizeof(double)); adj=calloc((size_t)Q*Q,1);
        for(u128 y=1;y<(u128)Mlift;y+=2) blocks(y,0,(long)(y%Q));
        /* populated (non-isolated) residues: have outgoing edges */
        int *pop=calloc(Q,sizeof(int)),np=0;
        for(int a=0;a<Q;a++){int out=0;for(int b=0;b<Q;b++)out+=adj[a*Q+b];if(out){pop[a]=1;np++;}}
        /* transitive closure */
        char *rc=calloc((size_t)Q*Q,1);
        for(int a=0;a<Q;a++){rc[a*Q+a]=1;for(int b=0;b<Q;b++)if(adj[a*Q+b])rc[a*Q+b]=1;}
        for(int k=0;k<Q;k++)for(int a=0;a<Q;a++)if(rc[a*Q+k])for(int b=0;b<Q;b++)if(rc[k*Q+b])rc[a*Q+b]=1;
        /* largest SCC = C_Q */
        int best=0,root=-1;
        for(int a=0;a<Q;a++){if(!pop[a])continue;int c=0;for(int b=0;b<Q;b++)if(pop[b]&&rc[a*Q+b]&&rc[b*Q+a])c++;
            if(c>best){best=c;root=a;}}
        int *inC=calloc(Q,sizeof(int)),N=0;
        if(root>=0)for(int b=0;b<Q;b++)if(pop[b]&&rc[root*Q+b]&&rc[b*Q+root]){inC[b]=1;N++;}
        int sconn=(best==np)||(N==np); /* C_Q strongly connected covers populated (non-leaf) */
        /* competing-component check (critique 10 step 4): count NONTRIVIAL SCCs (those with a
           cycle) and LEAF SINKS (reached, no outgoing). Unique nontrivial SCC = C_Q => no
           competing Perron component (sinks have no cycle, cycle-mean -inf). */
        int nNontriv=0; { int *seen=calloc(Q,sizeof(int));
            for(int a=0;a<Q;a++){ if(seen[a])continue;
                int sz=0,hasloop=0; for(int b=0;b<Q;b++)if(rc[a*Q+b]&&rc[b*Q+a]){seen[b]=1;sz++;}
                if(adj[a*Q+a])hasloop=1;
                if(sz>=2||hasloop)nNontriv++; }
            free(seen); }
        int nLeafSink=0; for(int a=0;a<Q;a++){ int in=0,out=0;
            for(int b=0;b<Q;b++){if(adj[b*Q+a])in=1;if(adj[a*Q+b])out=1;} if(in&&!out)nLeafSink++; }
        /* period of C_Q: BFS levels from root, period = gcd over C-edges of (lev[a]+1-lev[a']) */
        int *lev=malloc(Q*sizeof(int));for(int a=0;a<Q;a++)lev[a]=-1;
        int per=0; { int Qq[1024],h=0,t=0; lev[root]=0;Qq[t++]=root;
            while(h<t){int a=Qq[h++];for(int b=0;b<Q;b++)if(inC[b]&&adj[a*Q+b]){
                if(lev[b]<0){lev[b]=lev[a]+1;Qq[t++]=b;}}}
            for(int a=0;a<Q;a++)if(inC[a])for(int b=0;b<Q;b++)if(inC[b]&&adj[a*Q+b]){
                int d=lev[a]+1-lev[b]; per=gcd(per,d);} }
        long MQ=(long)(N-1)*(N-1)+1;
        /* non-coboundary gap on C_Q: row-normalise R within C_Q, power-iterate mean-zero */
        double *Rn=malloc((size_t)Q*Q*sizeof(double));
        for(int a=0;a<Q;a++){double rs=0;for(int b=0;b<Q;b++)if(inC[b])rs+=R[a*Q+b];
            for(int b=0;b<Q;b++)Rn[a*Q+b]=(inC[a]&&inC[b]&&rs>0)?R[a*Q+b]/rs:0;}
        double *f=malloc(Q*sizeof(double)),*g=malloc(Q*sizeof(double));
        for(int a=0;a<Q;a++)f[a]=inC[a]?((a*2654435761u)%1000)/1000.0+0.001:0;
        #define PRJ(v) do{double m=0;int cc=0;for(int a=0;a<Q;a++)if(inC[a]){m+=v[a];cc++;}if(cc)m/=cc;\
                          for(int a=0;a<Q;a++)v[a]=inC[a]?v[a]-m:0;}while(0)
        PRJ(f);double rho=0;
        for(int it=0;it<3000;it++){for(int b=0;b<Q;b++)g[b]=0;
            for(int a=0;a<Q;a++){if(!inC[a]||f[a]==0)continue;for(int b=0;b<Q;b++)if(inC[b]&&Rn[a*Q+b]!=0)g[b]+=f[a]*Rn[a*Q+b];}
            PRJ(g);double ng=n2(g,Q),nf=n2(f,Q);rho=ng/(nf>0?nf:1);if(ng>0)for(int a=0;a<Q;a++)f[a]=g[a]/ng;}
        int prim=(sconn&&per==1); int uniq=(nNontriv==1);
        printf("  %3d   %3d    %-3s        %3d     %6ld     %.4f   %3d     %3d        %s\n",
            Q,N,sconn?"YES":"NO",per,MQ,1-rho,nNontriv,nLeafSink, (prim&&uniq)?"YES":"NO");
        fprintf(cf,"Q=%d r=%d s=%d: |C_Q|=%d strongConn=%d period=%d M_Q=%ld kappa=%.4f primitive=%d nontrivSCC=%d leafSinks=%d uniqueRecurrent=%d\n",
            Q,r,s,N,sconn,per,MQ,1-rho,prim,nNontriv,nLeafSink,uniq);
        free(R);free(adj);free(pop);free(rc);free(inC);free(lev);free(Rn);free(f);free(g);
    }
    fclose(cf);
    printf("\n  C_Q, M_Q depend on Q ONLY (no L). period=1 & strongConn => primitive => Wielandt\n");
    printf("  accessibility M_Q=(|C_Q|-1)^2+1. kappa_Q>0 => every nontrivial char killed on C_Q.\n");
    printf("  Wrote cert_LQ.txt. (Combine with alpha_Q from bulk_accessibility for full certificate.)\n");
    return 0;
}
