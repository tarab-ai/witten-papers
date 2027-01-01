// Context (true and complete): pure mathematics and mathematical physics.
// Dense complex arithmetic in the even part of the algebra of 16 anticommuting variables (index = bit mask). sign(u,v)=(-1)^{#(i in u, j in v, i>j)}.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <complex.h>
static uint16_t S[65536]; static int ok=0; static uint16_t *lst[17]; static int cnt[17];
void init(void){ if(ok) return; for(int u=0;u<65536;u++){ uint16_t s=0; for(int i=0;i<16;i++) if(__builtin_popcount(u>>(i+1))&1) s|=1<<i; S[u]=s; cnt[__builtin_popcount(u)]++; }
  for(int d=0;d<17;d++){ lst[d]=malloc(2*cnt[d]+2); cnt[d]=0; } for(int u=0;u<65536;u++){ int d=__builtin_popcount(u); lst[d][cnt[d]++]=u; } ok=1; }
// out = a*b restricted to degree <= top ; a even with degree >= 2
void mul(const double complex*a,const double complex*b,double complex*out,int top){ init(); memset(out,0,65536*sizeof(double complex));
  for(int d=0;d<=top;d+=2) for(int i=0;i<cnt[d];i++){ int u=lst[d][i]; double complex x=a[u]; if(x==0) continue; uint16_t s=S[u];
    for(int e=0;e+d<=top;e+=2) for(int j=0;j<cnt[e];j++){ int v=lst[e][j]; if(u&v) continue; double complex y=b[v]; if(y==0) continue; out[u|v]+=(__builtin_popcount(v&s)&1)?-x*y:x*y; } } }
// R = sum_{n=0}^{8} c_n q^n , q of degree >= 2, all degrees (Horner, degree of R_n <= 16-2n)
void horner(const double complex*q,const double complex*c,double complex*R,double complex*tmp){ memset(R,0,65536*sizeof(double complex)); R[0]=c[8];
  for(int n=7;n>=0;n--){ mul(q,R,tmp,16-2*n); tmp[0]+=c[n]; memcpy(R,tmp,65536*sizeof(double complex)); } }
