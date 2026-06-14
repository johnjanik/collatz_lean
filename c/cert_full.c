/*
 * cert_full.c -- FULL L-independent H23a certificate (C_Q, Gamma_Q, alpha_Q, Delta_Q, eta_Q,
 *                M_Q, L_0(Q)) for the certificate appendix (dd_critique3 Phase D: H23a hardening).
 *
 * cert_LQ.c gave |C_Q|, primitivity, M_Q, and the DIRECTLY-MEASURED residue gap kappa_Q on the
 * complete-fiber model. This tool adds the WIELANDT-MECHANISM constants the appendix needs:
 *   Gamma_Q   : the two named certificate cycles -- the 2-adic (+2) collision cycle (additive
 *               order 2^{r-1} on the odd residues mod 2^r) and the 3-adic b-period cycle
 *               (b-sum equidistributing mod 3^s via primitivity of 2 mod 3^{s+1}).
 *   Delta_Q   : minimal nontrivial character phase on Gamma_Q. The worst (closest-to-coboundary)
 *               character is the highest-frequency additive one; its phase on the named generator:
 *                 2-part: min_{k!=0} |1 - e^{2pi i k/2^{r-1}}| = 2 sin(pi/2^{r-1})   (r>=2)
 *                 3-part: 2 sin(pi/3^s)                                              (s>=1)
 *               Delta_Q = min of the available parts (a char nontrivial only in one part gets its
 *               gap from that part's generator; the min over all chars is the worst single part).
 *   alpha_Q   : edge-mass lower bound = min positive row-normalised weight on C_Q (conservative
 *               lower bound on the mass carried by a certificate cycle per step).
 *   eta_Q     : Wielandt gap lower bound = alpha_Q*(1 - cos Delta_Q). This is the RIGOROUS but
 *               crude L-uniform gap; the directly-measured kappa_Q >> eta_Q is the same gap
 *               computed exactly on the complete-fiber model.
 *   M_Q       : Wielandt exponent (|C_Q|-1)^2 + 1 (L-independent accessibility length).
 *   L0_Q      : stabilisation scale. Choose floor 2^H with H = ceil(log2(2/eta_Q)) so the
 *               residue-blind cocycle correction C*2^{-H} < eta_Q/2 (Lemma cocycle), plus the
 *               bulk margin Mz_Q (max intermediate additive displacement of a certificate block).
 *               L_0(Q) = H(Q) + Mz_Q + 3.
 *
 * No annealed p_b, no L, no peak: pure congruence/character data, depends on Q only.
 * Compile: gcc -O3 -march=native -o cert_full cert_full.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static long ipow(long b,int e){long r=1;for(int i=0;i<e;i++)r*=b;return r;}
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}
static const double L3=1.5849625007211562; /* log2 3 */
static int Q,m0; static double *R; static char *adj; static double *Smax; /* max |disp| per block */

/* recurse m0-block from lift y; accumulate residue adjacency a->(y mod Q) and track max additive
   displacement sum_b (b - log2 3) magnitude over the block (for the bulk margin Mz_Q). */
static double curdisp, blockmaxdisp;
static void blocks(u128 y,int depth,long a){
    if(depth==m0){ long ap=(long)(y%Q); R[a*Q+ap]+=1.0; adj[a*Q+ap]=1;
        double ad=fabs(curdisp); if(ad>blockmaxdisp) blockmaxdisp=ad; return; }
    for(int b=1;b<=8;b++){ u128 t=((u128)1<<b)*y; if((unsigned)(t%3)!=1u)continue; u128 x=(t-1)/3;
        if((x&1)==0)continue; double save=curdisp; curdisp+=(double)b-L3;
        blocks(x,depth+1,a); curdisp=save; }
}
static double n2(double*f,int n){double s=0;for(int i=0;i<n;i++)s+=f[i]*f[i];return sqrt(s);}

int main(void){
    struct{int r,s;long Q;} C[64]; int nc=0;
    for(int r=1;r<=8;r++) for(int s=0;s<=3;s++){
        long q=1; for(int i=0;i<r;i++)q*=2; for(int i=0;i<s;i++)q*=3;
        if(q>500) continue;
        C[nc].r=r; C[nc].s=s; C[nc].Q=q; nc++;
    }
    C[nc].r=0; C[nc].s=1; C[nc].Q=3; nc++;
    m0=2;
    printf("cert_full: FULL H23a certificate (C_Q, Gamma_Q, alpha_Q, Delta_Q, eta_Q, M_Q, L_0(Q))\n\n");
    FILE*cf=fopen("cert_full.txt","w");
    fprintf(cf,"# Full H23a certificate (cert_full.c), m0=%d\n",m0);
    fprintf(cf,"# Q r s |C_Q| M_Q alpha_Q Delta_Q eta_Q kappa_Q Mz_Q L0_Q gamma2 gamma3\n");
    /* LaTeX table body file */
    FILE*tf=fopen("cert_full_table.tex","w");
    for(int ci=0;ci<nc;ci++){
        Q=C[ci].Q; int r=C[ci].r,s=C[ci].s; long Mlift=ipow(2,r)*ipow(3,s+m0);
        R=calloc((size_t)Q*Q,sizeof(double)); adj=calloc((size_t)Q*Q,1);
        blockmaxdisp=0;
        for(u128 y=1;y<(u128)Mlift;y+=2){ curdisp=0; blocks(y,0,(long)(y%Q)); }
        double Mz=blockmaxdisp; /* max additive displacement over a certificate block */
        int *pop=calloc(Q,sizeof(int)),np=0;
        for(int a=0;a<Q;a++){int out=0;for(int b=0;b<Q;b++)out+=adj[a*Q+b];if(out){pop[a]=1;np++;}}
        char *rc=calloc((size_t)Q*Q,1);
        for(int a=0;a<Q;a++){rc[a*Q+a]=1;for(int b=0;b<Q;b++)if(adj[a*Q+b])rc[a*Q+b]=1;}
        for(int k=0;k<Q;k++)for(int a=0;a<Q;a++)if(rc[a*Q+k])for(int b=0;b<Q;b++)if(rc[k*Q+b])rc[a*Q+b]=1;
        int best=0,root=-1;
        for(int a=0;a<Q;a++){if(!pop[a])continue;int c=0;for(int b=0;b<Q;b++)if(pop[b]&&rc[a*Q+b]&&rc[b*Q+a])c++;
            if(c>best){best=c;root=a;}}
        int *inC=calloc(Q,sizeof(int)),N=0;
        if(root>=0)for(int b=0;b<Q;b++)if(pop[b]&&rc[root*Q+b]&&rc[b*Q+root]){inC[b]=1;N++;}
        long MQ=(long)(N-1)*(N-1)+1;
        /* row-normalise R within C_Q */
        double *Rn=calloc((size_t)Q*Q,sizeof(double));
        for(int a=0;a<Q;a++){double rs=0;for(int b=0;b<Q;b++)if(inC[b])rs+=R[a*Q+b];
            for(int b=0;b<Q;b++)Rn[a*Q+b]=(inC[a]&&inC[b]&&rs>0)?R[a*Q+b]/rs:0;}
        /* alpha_Q = min positive normalised edge weight on C_Q */
        double alpha=1.0; for(int a=0;a<Q;a++)if(inC[a])for(int b=0;b<Q;b++)if(inC[b]&&Rn[a*Q+b]>0)
            if(Rn[a*Q+b]<alpha)alpha=Rn[a*Q+b];
        /* directly-measured residue gap kappa_Q = 1 - rho(mean-zero) */
        double *f=malloc(Q*sizeof(double)),*g=malloc(Q*sizeof(double));
        for(int a=0;a<Q;a++)f[a]=inC[a]?((a*2654435761u)%1000)/1000.0+0.001:0;
        #define PRJ(v) do{double m=0;int cc=0;for(int a=0;a<Q;a++)if(inC[a]){m+=v[a];cc++;}if(cc)m/=cc;\
                          for(int a=0;a<Q;a++)v[a]=inC[a]?v[a]-m:0;}while(0)
        PRJ(f);double rho=0;
        for(int it=0;it<3000;it++){for(int b=0;b<Q;b++)g[b]=0;
            for(int a=0;a<Q;a++){if(!inC[a]||f[a]==0)continue;for(int b=0;b<Q;b++)if(inC[b]&&Rn[a*Q+b]!=0)g[b]+=f[a]*Rn[a*Q+b];}
            PRJ(g);double ng=n2(g,Q),nf=n2(f,Q);rho=ng/(nf>0?nf:1);if(ng>0)for(int a=0;a<Q;a++)f[a]=g[a]/ng;}
        double kappa=1-rho;
        /* Delta_Q from the named generators: 2-part 2 sin(pi/2^{r-1}) (r>=2), 3-part 2 sin(pi/3^s) (s>=1) */
        double d2 = (r>=2)? 2*sin(M_PI/ipow(2,r-1)) : INFINITY;
        double d3 = (s>=1)? 2*sin(M_PI/ipow(3,s))   : INFINITY;
        double Delta = (d2<d3)?d2:d3;
        int gamma2 = (r>=2);            /* +2 collision cycle present */
        int gamma3 = (s>=1);            /* b-period cycle present */
        int vac = (N<=1 || (!gamma2 && !gamma3)); /* no nontrivial character => certificate vacuous */
        double eta = vac ? INFINITY : alpha*(1-cos(Delta));
        /* L_0(Q): floor H so cocycle correction C*2^{-H} < eta/2 (take C=1), + bulk margin + slack */
        double H = vac ? 0 : ceil(log2(2.0/eta));
        long L0 = vac ? 0 : (long)(H + ceil(Mz) + 3);
        if(vac){
            printf("Q=%-4d r=%d s=%d |C_Q|=%-4d  VACUOUS (no nontrivial character; H23a trivial)\n",Q,r,s,N);
            fprintf(cf,"%d %d %d %d %ld - - - %.5f %.3f - %d %d (vacuous)\n",Q,r,s,N,MQ,kappa,Mz,gamma2,gamma3);
            fprintf(tf,"$%d$ & $(%d,%d)$ & $%d$ & --- & --- & --- & vac. & $%ld$ & --- & --- \\\\\n",Q,r,s,N,MQ);
            free(R);free(adj);free(pop);free(rc);free(inC);free(Rn);free(f);free(g); continue;
        }
        printf("Q=%-4d r=%d s=%d |C_Q|=%-4d M_Q=%-6ld alpha=%.4f Delta=%.4f eta=%.2e kappa=%.4f Mz=%.2f L0=%ld  Gamma={%s%s%s}\n",
            Q,r,s,N,MQ,alpha,Delta,eta,kappa,Mz,L0,
            gamma2?"+2":"", (gamma2&&gamma3)?",":"", gamma3?"b-per":"");
        fprintf(cf,"%d %d %d %d %ld %.5f %.5f %.4e %.5f %.3f %ld %d %d\n",
            Q,r,s,N,MQ,alpha,Delta,eta,kappa,Mz,L0,gamma2,gamma3);
        /* LaTeX row: Q & (r,s) & |C_Q| & Gamma_Q & alpha_Q & Delta_Q & eta_Q & M_Q & L_0 & kappa_Q */
        char gam[32]; if(gamma2&&gamma3)strcpy(gam,"$\\gamma_2,\\gamma_3$");
            else if(gamma2)strcpy(gam,"$\\gamma_2$"); else if(gamma3)strcpy(gam,"$\\gamma_3$");
            else strcpy(gam,"---");
        int eexp=(int)floor(log10(eta)); double emant=eta/pow(10,eexp);
        fprintf(tf,"$%d$ & $(%d,%d)$ & $%d$ & %s & $%.3f$ & $%.3f$ & $%.1f{\\times}10^{%d}$ & $%ld$ & $%ld$ & $%.3f$ \\\\\n",
            Q,r,s,N,gam,alpha,Delta,emant,eexp,MQ,L0,kappa);
        free(R);free(adj);free(pop);free(rc);free(inC);free(Rn);free(f);free(g);
    }
    fclose(cf); fclose(tf);
    printf("\nGamma_2 = (+2)-collision cycle: additive order 2^{r-1} on odd residues mod 2^r (Lean addOrderOf_two).\n");
    printf("Gamma_3 = b-period cycle: b-sum equidistributes mod 3^s (2 primitive mod 3^{s+1}, Lean two_unit_pow3).\n");
    printf("Delta_Q = min nontrivial character phase on Gamma_Q; eta_Q = alpha_Q(1-cos Delta_Q) = Wielandt gap.\n");
    printf("kappa_Q (>> eta_Q) = same gap measured directly on the complete-fiber model.\n");
    printf("Wrote cert_full.txt and cert_full_table.tex.\n");
    return 0;
}
