/*
 * fib3_check.c -- resolve the 3-adic fiber degree (critique #2)
 *
 * Critique: for FIXED b on admissible y (y mod 3 fixed), the map
 *   y mod 3^{s+1}  ->  x = (2^b y - 1)/3  mod 3^s
 * is a BIJECTION (2^b is a unit mod 3^{s+1}, so 2^b y == 1+3x has a unique y), NOT 3-to-1.
 * The earlier "uniform 3-to-1" tally conflated the two parities (two different b).
 * The real 3-adic character killing must come from SUMMING over admissible b, using that
 * 2 is a primitive root mod 3^{s+1} so 2^b (fixed parity) equidistributes mod 3^{s+1}.
 *
 * This tool checks: (1) per-fixed-b fiber degree on admissible y; (2) whether summing over
 * admissible b in a fixed parity equidistributes x mod 3^s (the corrected mechanism).
 */
#include <stdio.h>
#include <stdlib.h>

static long ipow(int base,int e){long r=1;for(int i=0;i<e;i++)r*=base;return r;}

int main(void){
    printf("fib3_check: 3-adic fiber degree (critique #2)\n\n");
    for(int s=1;s<=4;s++){
        long M=ipow(3,s), Mp=ipow(3,s+1);
        printf("s=%d (mod 3^%d=%ld; lift mod 3^%d=%ld):\n",s,s,M,s+1,Mp);
        /* (1) per fixed b: count preimages y mod 3^{s+1} for each target x mod 3^s, on admissible y */
        for(int b=1;b<=2;b++){
            long *cnt=calloc(M,sizeof(long)); long nadm=0;
            for(long y=0;y<Mp;y++){
                if(((( (long)1<<b)%3)*(y%3))%3 != 1) continue;  /* 2^b y == 1 mod 3 */
                nadm++;
                /* x = (2^b y - 1)/3 mod 3^s ; (2^b y -1) divisible by 3 since 2^b y==1 mod3 */
                long num = (((long)1<<b)*y - 1);
                long x = (num/3) % M; if(x<0)x+=M; cnt[x]++;
            }
            long mn=Mp,mx=0; for(long c=0;c<M;c++){if(cnt[c]<mn)mn=cnt[c];if(cnt[c]>mx)mx=cnt[c];}
            printf("   b=%d (fixed): %ld admissible y; preimages per target x mod 3^s: min=%ld max=%ld => %s\n",
                b,nadm,mn,mx, (mn==1&&mx==1)?"BIJECTION":(mn==mx?"uniform deg>1":"NONuniform"));
            free(cnt);
        }
        /* (2) corrected mechanism: 2 primitive root mod 3^{s+1}? order of 2 = 2*3^s ? */
        long ord=1, p=2%Mp; while(p!=1){p=(p*2)%Mp; ord++; if(ord>2*Mp)break;}
        printf("   ord_2 mod 3^%d = %ld  (2*3^%d = %ld) => 2 is %s; so 2^b (fixed parity) takes %ld values mod 3^%d\n",
            s+1,ord,s,2*M, (ord==2*M)?"PRIMITIVE root":"NOT primitive", ord/2, s+1);
        /* sum over admissible b (fixed parity, b=1..2*3^s) for a fixed y: does x mod 3^s equidistribute? */
        long yfix = (s%2? 2:2); /* pick y%3=2 => odd b */
        /* choose y ≡ 2 mod 3, e.g. y = 2 */
        long *cb=calloc(M,sizeof(long)); long nb=0;
        for(int b=1;b<=2*(int)M;b+=2){ /* odd b, admissible for y%3=2 */
            long num=((long)1<<(b%60)); /* avoid overflow: use 2^b mod Mp */
            long p2=1; for(int i=0;i<b;i++)p2=(p2*2)%Mp;
            long val=(p2*2 - 1); /* 2^b * y(=2) - 1 */ val%=Mp; if(val<0)val+=Mp;
            if(val%3!=0)continue; long x=(val/3)%M; cb[x]++; nb++; (void)num;
        }
        long mn2=nb,mx2=0; for(long c=0;c<M;c++){if(cb[c]<mn2)mn2=cb[c];if(cb[c]>mx2)mx2=cb[c];}
        printf("   sum over odd b (y=2): %ld terms, x mod 3^s counts min=%ld max=%ld => %s\n\n",
            nb,mn2,mx2,(mn2==mx2)?"EQUIDISTRIBUTES (b-sum mechanism)":"not equidist");
        free(cb);
    }
    return 0;
}
