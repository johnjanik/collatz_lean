#include <stdio.h>
#include <math.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int v2u(u128 t){int c=0;while((t&1)==0){t>>=1;c++;}return c;}
int main(){
  // critical V (A=6) to 2^30; measure b-word of the ASCENT (floor->peak): b=1 fraction, mean b
  long nstep=0,n1=0; double sumb=0; long K=0;
  for(u64 V=4097; V<(1ULL<<30); V+=2){
    u128 a=V,P=V; int steps=0; // first pass: find peak
    while(steps<2000){u128 t=3*a+1;int b=v2u(t);a=t>>b;if(a>P)P=a;if(a<(u128)V)break;steps++;}
    if((u128)V*V > (P<<6)) continue; K++;
    // second pass: walk ascent, collect b until value reaches peak P
    a=V; steps=0;
    while(steps<2000){u128 t=3*a+1;int b=v2u(t);u128 an=t>>b;
      nstep++; sumb+=b; if(b==1)n1++;
      a=an; if(a>=P) break; if(a<(u128)V) break; steps++;}
  }
  printf("critical floors K=%ld; ASCENT b-word over %ld steps:\n",K,nstep);
  printf("  b=1 fraction = %.4f   (s*=1 tilt predicts 3/4 = 0.7500)\n",(double)n1/nstep);
  printf("  mean b       = %.4f   (s*=1 tilt predicts 4/3 = 1.3333)\n",sumb/nstep);
  double f=(double)n1/nstep;
  printf("  => H_2(b=1 frac) = %.4f  (dimension formula d=H_2(p~1); pressure pred H_2(3/4)=0.8113)\n",
    -f*log2(f)-(1-f)*log2(1-f));
  return 0;
}
