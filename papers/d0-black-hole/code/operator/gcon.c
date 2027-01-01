/* Context (true and complete): mathematical physics, test of M-theory; exterior-algebra matrix product, used by fast.py.
   C[K] += sg * A[I] . B[J] for a list of triples sorted by K; blocks A[I] = na x nc, B[J] = nc x nb. */
#include <pthread.h>
#include <string.h>
#include <stdlib.h>
typedef struct {long a,b;const int*I,*J,*K;const signed char*sg;long na,nb,nc;const double*A,*B;double*C;const char*za,*zb;} job;
static void*run(void*v){job*j=v;long na=j->na,nb=j->nb,nc=j->nc;
 for(long t=j->a;t<j->b;t++){ if(j->za[j->I[t]]||j->zb[j->J[t]])continue;
  const double*A=j->A+(long)j->I[t]*na*nc,*B=j->B+(long)j->J[t]*nc*nb;double*C=j->C+(long)j->K[t]*na*nb;double s=j->sg[t];
  for(long x=0;x<na;x++)for(long z=0;z<nc;z++){double c=s*A[x*nc+z];if(c==0)continue;const double*b=B+z*nb;double*o=C+x*nb;for(long y=0;y<nb;y++)o[y]+=c*b[y];}}
 return 0;}
void gcon(long nt,const int*I,const int*J,const int*K,const signed char*sg,long na,long nb,long nc,long NP,long NQ,const double*A,const double*B,double*C,int th){
 char*za=malloc(NP),*zb=malloc(NQ);
 for(long p=0;p<NP;p++){za[p]=1;for(long x=0;x<na*nc;x++)if(A[p*na*nc+x]!=0){za[p]=0;break;}}
 for(long p=0;p<NQ;p++){zb[p]=1;for(long x=0;x<nb*nc;x++)if(B[p*nb*nc+x]!=0){zb[p]=0;break;}}
 pthread_t T[64];job S[64];long a=0;
 for(int i=0;i<th;i++){long b=i==th-1?nt:nt*(i+1)/th;if(b<a)b=a;while(b<nt&&b>0&&K[b]==K[b-1])b++;S[i]=(job){a,b,I,J,K,sg,na,nb,nc,A,B,C,za,zb};a=b;pthread_create(&T[i],0,run,&S[i]);}
 for(int i=0;i<th;i++)pthread_join(T[i],0);free(za);free(zb);}
