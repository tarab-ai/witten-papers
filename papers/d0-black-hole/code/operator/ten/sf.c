// Context (true and complete): pure mathematics and mathematical physics.
// Products of superfields: components x monomials in 16 anticommuting variables x Taylor coefficients in r. Sparse in components and monomials.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <dispatch/dispatch.h>
typedef struct { const int64_t *ptr; const uint16_t *mono; const double *val; int nt; } F;
static uint16_t S[65536]; static int32_t rk[65536]; static int cnt[17]; static uint16_t *lst[17]; static int ready=0;
void init(void){ if(ready) return; for(int d=0;d<17;d++) cnt[d]=0;
  for(int u=0;u<65536;u++) cnt[__builtin_popcount(u)]++; for(int d=0;d<17;d++){ lst[d]=malloc(2*cnt[d]); cnt[d]=0; }
  for(int u=0;u<65536;u++){ int d=__builtin_popcount(u); rk[u]=cnt[d]; lst[d][cnt[d]++]=u;
    uint16_t s=0; for(int i=0;i<16;i++) if(__builtin_popcount(u>>(i+1))&1) s|=1<<i; S[u]=s; }   // sign(u,v)=(-1)^{#(i in u, j in v, i>j)}
  ready=1; }
typedef struct { int nc,nt; int64_t *ptr; uint16_t **m; double **v; } H;
// npair degree pairs; A[p],B[p]; triples grouped by output component: tp[ic]..tp[ic+1]
void* bil(int npair,const F*A,const F*B,int nc,const int64_t*tp,const int32_t*ia,const int32_t*ib,const double*cf,int d,int nt,double eps){
  init(); H*h=malloc(sizeof(H)); h->nc=nc;h->nt=nt;h->ptr=calloc(nc+1,8);h->m=calloc(nc,sizeof(void*));h->v=calloc(nc,sizeof(void*)); int nm=cnt[d];
  dispatch_apply(nc,dispatch_get_global_queue(QOS_CLASS_USER_INITIATED,0),^(size_t ic){
    if(tp[ic]==tp[ic+1]) return; double*buf=NULL;
    for(int p=0;p<npair;p++){ F a=A[p],b=B[p]; int ta=a.nt<nt?a.nt:nt;
      for(int64_t t=tp[ic];t<tp[ic+1];t++){ int64_t a0=a.ptr[ia[t]],a1=a.ptr[ia[t]+1],b0=b.ptr[ib[t]],b1=b.ptr[ib[t]+1]; if(a0==a1||b0==b1) continue;
        if(!buf) buf=calloc((size_t)nm*nt,8);
        for(int64_t x=a0;x<a1;x++){ uint16_t u=a.mono[x],s=S[u]; const double*va=a.val+x*a.nt;
          for(int64_t y=b0;y<b1;y++){ uint16_t v=b.mono[y]; if(u&v) continue; double c=(__builtin_popcount(v&s)&1)?-cf[t]:cf[t]; double*o=buf+(size_t)rk[u|v]*nt; const double*vb=b.val+y*b.nt;
            for(int i=0;i<ta;i++){ double q=c*va[i]; if(q==0) continue; int jm=nt-i<b.nt?nt-i:b.nt; for(int j=0;j<jm;j++) o[i+j]+=q*vb[j]; } } } } }
    if(!buf) return; double mx[64]; for(int i=0;i<nt;i++) mx[i]=0; for(int64_t x=0;x<nm;x++) for(int i=0;i<nt;i++){ double q=fabs(buf[x*nt+i]); if(q>mx[i]) mx[i]=q; }
    int64_t n=0; for(int64_t x=0;x<nm;x++){ int k=0; for(int i=0;i<nt;i++) if(fabs(buf[x*nt+i])>eps*mx[i]) k=1; if(k) n++; }
    h->ptr[ic+1]=n; uint16_t*m=malloc(2*n+2); double*w=malloc(8*n*nt+8); n=0;
    for(int64_t x=0;x<nm;x++){ int k=0; for(int i=0;i<nt;i++) if(fabs(buf[x*nt+i])>eps*mx[i]) k=1; if(k){ m[n]=lst[d][x]; memcpy(w+n*nt,buf+x*nt,8*nt); n++; } }
    h->m[ic]=m;h->v[ic]=w; free(buf); });
  for(int i=0;i<nc;i++) h->ptr[i+1]+=h->ptr[i]; return h; }
// linear combination: out[ic] += cf * A[kf][ia], triples grouped by output component
void* lcomb(const F*A,int nc,const int64_t*tp,const int32_t*kf,const int32_t*ia,const double*cf,int d,int nt,double eps){
  init(); H*h=malloc(sizeof(H)); h->nc=nc;h->nt=nt;h->ptr=calloc(nc+1,8);h->m=calloc(nc,sizeof(void*));h->v=calloc(nc,sizeof(void*)); int nm=cnt[d]; int st=nc>4096?64:(nc>256?8:1); int nb=(nc+st-1)/st;
  dispatch_apply(nb,dispatch_get_global_queue(QOS_CLASS_USER_INITIATED,0),^(size_t ib){ double*buf=NULL; uint8_t*hit=NULL;
   for(int ic=ib*st;ic<(int)((ib+1)*st)&&ic<nc;ic++){ int any=0;
    for(int64_t t=tp[ic];t<tp[ic+1];t++){ F a=A[kf[t]]; int64_t a0=a.ptr[ia[t]],a1=a.ptr[ia[t]+1]; if(a0==a1) continue; int ta=a.nt<nt?a.nt:nt;
      if(!buf){ buf=calloc((size_t)nm*nt,8); } any=1;
      for(int64_t x=a0;x<a1;x++){ double*o=buf+(size_t)rk[a.mono[x]]*nt; const double*va=a.val+x*a.nt; for(int i=0;i<ta;i++) o[i]+=cf[t]*va[i]; } }
    if(!any) continue; double mx[64]; for(int i=0;i<nt;i++) mx[i]=0; for(int64_t x=0;x<nm;x++) for(int i=0;i<nt;i++){ double q=fabs(buf[x*nt+i]); if(q>mx[i]) mx[i]=q; }
    int64_t n=0; for(int64_t x=0;x<nm;x++){ int k=0; for(int i=0;i<nt;i++) if(fabs(buf[x*nt+i])>eps*mx[i]) k=1; if(k) n++; }
    h->ptr[ic+1]=n; uint16_t*m=malloc(2*n+2); double*w=malloc(8*n*nt+8); n=0;
    for(int64_t x=0;x<nm;x++){ int k=0; for(int i=0;i<nt;i++) if(fabs(buf[x*nt+i])>eps*mx[i]) k=1; if(k){ m[n]=lst[d][x]; memcpy(w+n*nt,buf+x*nt,8*nt); n++; } }
    h->m[ic]=m;h->v[ic]=w; memset(buf,0,(size_t)nm*nt*8); }
   free(buf); });
  for(int i=0;i<nc;i++) h->ptr[i+1]+=h->ptr[i]; return h; }
int64_t nnz(void*p){ H*h=p; return h->ptr[h->nc]; }
void fetch(void*p,int64_t*ptr,uint16_t*mono,double*val){ H*h=p; memcpy(ptr,h->ptr,8*(h->nc+1));
  for(int i=0;i<h->nc;i++) if(h->m[i]){ int64_t n=h->ptr[i+1]-h->ptr[i]; memcpy(mono+h->ptr[i],h->m[i],2*n); memcpy(val+h->ptr[i]*h->nt,h->v[i],8*n*h->nt); free(h->m[i]);free(h->v[i]); }
  free(h->ptr);free(h->m);free(h->v);free(h); }
