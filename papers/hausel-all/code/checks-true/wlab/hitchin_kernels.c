/* Context (true and complete): element integrals of a finite element method for Hitchin's equations on Riemann surfaces (pure mathematics). Nothing to do with cryptography or security.
   All loops over triangles run on all cores. 2x2 complex matrices are stored by rows. Formulas: see hitchin.py. */
#include <complex.h>
#include <dispatch/dispatch.h>
#include <string.h>
#include <math.h>
typedef double complex Z;
#define M(C,A,B) do{ Z c0=(A)[0]*(B)[0]+(A)[1]*(B)[2],c1=(A)[0]*(B)[1]+(A)[1]*(B)[3],c2=(A)[2]*(B)[0]+(A)[3]*(B)[2],c3=(A)[2]*(B)[1]+(A)[3]*(B)[3]; (C)[0]=c0;(C)[1]=c1;(C)[2]=c2;(C)[3]=c3; }while(0)
static inline Z tr2(const Z*a,const Z*b){ return a[0]*b[0]+a[1]*b[2]+a[2]*b[1]+a[3]*b[3]; }
static inline void inv(Z*r,const Z*h){ Z d=h[0]*h[3]-h[1]*h[2]; r[0]=h[3]/d; r[3]=h[0]/d; r[1]=-h[1]/d; r[2]=-h[2]/d; }
static inline void dagger(Z*r,const Z*a){ r[0]=conj(a[0]); r[1]=conj(a[2]); r[2]=conj(a[1]); r[3]=conj(a[3]); }
static inline void comm(Z*r,const Z*a,const Z*b){ Z p[4],q[4]; M(p,a,b); M(q,b,a); for(int i=0;i<4;i++) r[i]=p[i]-q[i]; }
#define CHUNK 512
#define PARFOR(nt) long nc=((nt)+CHUNK-1)/CHUNK; dispatch_apply(nc,dispatch_get_global_queue(QOS_CLASS_USER_INITIATED,0),^(size_t ch){ long hi=(ch+1)*CHUNK<(nt)?(ch+1)*CHUNK:(nt); for(long t=ch*CHUNK;t<hi;t++){
#define ENDFOR }});
/* metric Hk[t][k] = Mk^* H Mk at the corners and, if X, the test functions X[t][k][m] = Gk^-1 sigma_m Gk, Gk = G Mk, G upper triangular with H = G^* G */
void hk_corners(long nt,const long*T,const Z*Mk,const Z*H,Z*Hk,Z*X){ PARFOR(nt) for(int k=0;k<3;k++){ const Z*m=Mk+4*(3*t+k),*h=H+4*T[3*t+k]; Z d[4],p[4]; dagger(d,m); M(p,d,h); M(p,p,m); memcpy(Hk+4*(3*t+k),p,sizeof p);
  if(X){ double g0=sqrt(creal(h[0])); Z g1=h[1]/g0; double g3=sqrt(creal(h[3])-creal(g1*conj(g1))); Z G[4]={g0,g1,0,g3},Gk[4],Gi[4]; M(Gk,G,m); inv(Gi,Gk);
    static const double S[3][8]={{0,0,1,0,1,0,0,0},{0,0,0,-1,0,1,0,0},{1,0,0,0,0,0,-1,0}}; for(int j=0;j<3;j++){ Z q[4]; M(q,Gi,(const Z*)S[j]); M(X+4*(9*t+3*k+j),q,Gk); } } }
ENDFOR }
/* residual R[t][k][m] and (if J) its derivative J[t][3k+m][3l+n] in the direction H_l -> G^*(1+eps sigma_n)G */
void hk_newton(long nt,int nq,const double*lam,const Z*dz,const double*ar,const Z*H,const Z*X,const Z*f,double*R,double*J){ PARFOR(nt)
  const Z*h=H+12*t,*x=X+36*t,*g=dz+3*t; Z dH[4]={0}; for(int k=0;k<3;k++)for(int i=0;i<4;i++) dH[i]+=g[k]*h[4*k+i];
  Z th[4]={0},Cw[3][4]; memset(Cw,0,sizeof Cw); double a=ar[t];
  Z dth[9][4],dC[9][3][4]; if(J){ memset(dth,0,sizeof dth); memset(dC,0,sizeof dC); }
  Z Y[9][4]; if(J) for(int l=0;l<3;l++)for(int n=0;n<3;n++) M(Y[3*l+n],h+4*l,x+4*(3*l+n));
  for(int q=0;q<nq;q++){ const double*w=lam+3*q; Z Hq[4]={0},Hi[4],T1[4],fs[4],fd[4],C[4]; const Z*ff=f+4*(nq*t+q); for(int k=0;k<3;k++)for(int i=0;i<4;i++) Hq[i]+=w[k]*h[4*k+i];
    inv(Hi,Hq); M(T1,Hi,dH); for(int i=0;i<4;i++) th[i]+=T1[i]/nq; dagger(fd,ff); M(fs,Hi,fd); M(fs,fs,Hq); comm(C,ff,fs); for(int k=0;k<3;k++)for(int i=0;i<4;i++) Cw[k][i]+=w[k]*C[i]/nq;
    if(J) for(int l=0;l<3;l++)for(int n=0;n<3;n++){ int c=3*l+n; Z W[4],P[4],V[4]; M(W,Hi,Y[c]); M(P,W,T1); for(int i=0;i<4;i++) dth[c][i]+=(g[l]*W[i]-w[l]*P[i])/nq; comm(V,fs,W); comm(V,ff,V); for(int k=0;k<3;k++)for(int i=0;i<4;i++) dC[c][k][i]+=w[k]*w[l]*V[i]/nq; } }
  for(int k=0;k<3;k++)for(int m=0;m<3;m++){ const Z*xx=x+4*(3*k+m); Z gb=conj(g[k]); R[9*t+3*k+m]=a*creal(gb*tr2(xx,th)+tr2(xx,Cw[k])); if(J) for(int c=0;c<9;c++) J[81*t+9*(3*k+m)+c]=a*creal(gb*tr2(xx,dth[c])+tr2(xx,dC[c][k])); }
ENDFOR }
/* energy matrix of s -> (dbar s,[phi,s]): N[t][a][b]=<D''X_a,D''X_b>, right sides rhs[c][t][a]=<D''X_a,a0_c>, and e0[t][c][d]=<a0_c,a0_d>; a0_c a constant matrix (coefficient of dzbar) on each triangle */
void hk_gram(long nt,int nq,const double*lam,const Z*dz,const double*ar,const Z*H,const Z*X,const Z*f,int nc0,const Z*a0,Z*N,Z*rhs,Z*e0){ PARFOR(nt)
  const Z*h=H+12*t,*x=X+36*t,*g=dz+3*t; Z*n=N+81*t; memset(n,0,81*sizeof(Z)); for(int c=0;c<nc0;c++) memset(rhs+9*(nt*c+t),0,9*sizeof(Z)); memset(e0+nc0*nc0*t,0,nc0*nc0*sizeof(Z)); double w0=2*ar[t]/nq;
  for(int q=0;q<nq;q++){ const double*w=lam+3*q; Z Hq[4]={0}; const Z*ff=f+4*(nq*t+q); for(int k=0;k<3;k++)for(int i=0;i<4;i++) Hq[i]+=w[k]*h[4*k+i];
    double g0=sqrt(creal(Hq[0])); Z g1=Hq[1]/g0; double g3=sqrt(creal(Hq[3])-creal(g1*conj(g1))); Z G[4]={g0,g1,0,g3},Gi[4]={1/g0,-g1/(g0*g3),0,1/g3}; Z A[9][4],B[9][4],F[8][4];
    for(int k=0;k<3;k++)for(int m=0;m<3;m++){ int c=3*k+m; const Z*xx=x+4*c; Z P[4],Q[4]; M(P,G,xx); M(P,P,Gi); comm(Q,ff,xx); M(Q,G,Q); M(Q,Q,Gi); for(int i=0;i<4;i++){ A[c][i]=conj(g[k])*P[i]; B[c][i]=w[k]*Q[i]; } }
    for(int c=0;c<nc0;c++){ M(F[c],G,a0+4*(nt*c+t)); M(F[c],F[c],Gi); }
    for(int a=0;a<9;a++)for(int b=0;b<9;b++){ Z s=0; for(int i=0;i<4;i++) s+=conj(A[a][i])*A[b][i]+conj(B[a][i])*B[b][i]; n[9*a+b]+=w0*s; }
    for(int c=0;c<nc0;c++){ for(int a=0;a<9;a++){ Z s=0; for(int i=0;i<4;i++) s+=conj(A[a][i])*F[c][i]; rhs[9*(nt*c+t)+a]+=w0*s; } for(int d=0;d<nc0;d++){ Z s=0; for(int i=0;i<4;i++) s+=conj(F[c][i])*F[d][i]; e0[nc0*(nc0*t+c)+d]+=w0*s; } } }
ENDFOR }
/* sum element matrices E[t][3a+m][3b+n] into 3x3 blocks stored by columns; pos[t][a][b] = number of the block. w doubles per entry (1 real, 2 complex) */
void hk_scatter(long nt,const int*pos,const double*E,int w,double*out){ for(long t=0;t<nt;t++)for(int a=0;a<3;a++)for(int b=0;b<3;b++){ double*o=out+(long)9*w*pos[9*t+3*a+b]; for(int n=0;n<3;n++)for(int m=0;m<3;m++)for(int c=0;c<w;c++) o[w*(3*n+m)+c]+=E[w*(81*t+9*(3*a+m)+3*b+n)+c]; } }
