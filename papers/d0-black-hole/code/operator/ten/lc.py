# Context (true and complete): pure mathematics and mathematical physics.
# Light-cone density (loopdens.py, at most nine curved directions) on Schwarzschild_{m+2} x flat at r=1, x=(r0/r)^(m-1), K=a d_t+b d_w (Lorentzian t).
import sys; sys.path.insert(0,__file__.rsplit('/',2)[0])
import numpy as np, schw_data as S
from loopdens import terms
def data(x,m):
    p=m-1; pw=S.power; D=2+m; X=x*pw(-(p+2.)); h=-x*pw(-float(p)); h[0]+=1; sh=S.sqrt_(h); R=np.zeros((D,)*4+(S.N,),complex)
    def put(a,b,c): R[a,b,a,b]=R[b,a,b,a]=c*X; R[a,b,b,a]=R[b,a,a,b]=-c*X
    put(0,1,m*(m-1)/2)
    for i in range(2,D):
        put(0,i,-(m-1)/2);put(1,i,-(m-1)/2)
        for j in range(i+1,D): put(i,j,1.)
    w1=-.5*S.mul(S.ddr(h),S.inv(sh)); w2=-S.mul(sh,pw(-1.))
    def D_(T):
        n=T.ndim-1; o=np.zeros((D,)+T.shape,complex); o[1]=S.mul(sh,S.ddr(T))
        for a in range(D):
            if a==1: continue
            w=w1 if a==0 else w2
            for i in range(n):
                t=np.moveaxis(T,i,0); z=np.zeros_like(t); z[1]=S.mul(w,t[a]); z[a]=-S.mul(w,t[1]); o[a]+=np.moveaxis(z,0,i)
        return o
    DR=D_(R); return [np.real(t[...,0]) for t in (R,DR,D_(DR))]
def lc_terms(x,m,insert): # terms for K=d_t' (Euclidean, unit coefficient): K_1=sqrt(h), D_2K_1=h'/2
    R,DR,DDR=data(x,m); D=m+2; K=np.zeros(D); K[0]=(1-x)**.5; A=np.zeros((D,D)); A[1,0]=(m-1)*x/2; A[0,1]=-A[1,0]; return terms(R,DR,DDR,K,A,insert=insert)
def lc_density(T,x,a,b,base):   # a -> i a
    k=(b*b-a*a*(1-x))**.5; return sum((v*(1j*a)**(j+c)).real*k**(-base-j-c) for (g,j,c,e),v in T.items())
