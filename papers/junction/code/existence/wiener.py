# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""Rigorous arithmetic with functions on the hexagonal torus T^2 = {(a,b)}, characters e^{i(m a + n b)}, |k| = sqrt(m^2 - m n + n^2) (a norm).
A function is a pair (c, rho): c = array of real or complex Fourier coefficients, |m|,|n| <= M (exact doubles), rho >= 0:  the true function f satisfies
      || f - sum c_k e^{ik.th} ||_del <= rho ,     ||f||_del = sum |f_k| e^{del |k|}      (del fixed for the whole program; a Banach algebra).
Rounding: the sums of products are formed exactly with integers (fixed point, 2^-120) and rounded once; norms and radii are multiplied by 1 + 1e-12,
which covers the (few thousand) rounding errors made in computing them."""
import numpy as np
from scipy.signal import convolve2d
from mpmath import iv, mp
iv.prec=100; U=2.**-53; UP=1+1e-12
class Alg:
    def __init__(s,M,dele):
        s.M,s.dele=M,float(dele); r=np.arange(-M,M+1); s.m,s.n=np.meshgrid(r,r,indexing='ij'); s.N=s.m**2-s.m*s.n+s.n**2
        s.w=np.exp(s.dele*np.sqrt(s.N))*UP                    # upper bound of the weight
        s.one=F(s,np.where(s.N==0,1.,0.),0.)
    def zero(s): return F(s,np.zeros_like(s.w),0.)
    def __call__(s,c,rho=0.): c=np.asarray(c); return F(s,c.astype(complex if np.iscomplexobj(c) else float),float(rho))
    def weight2(s):                                           # weight on the box of size 2M (for products)
        if not hasattr(s,'_w2'):
            r=np.arange(-2*s.M,2*s.M+1); m,n=np.meshgrid(r,r,indexing='ij'); s._w2=np.exp(s.dele*np.sqrt(m*m-m*n+n*n))*UP
        return s._w2
SH=120                                                        # fixed point: doubles times 2^120, exact down to 2^-120 (smaller parts are cut: error < 2^-120 per coefficient)
def iv_int(y): m,e=np.frexp(y); m=int(np.ldexp(m,53)); e=int(e)-53+SH; return m<<e if e>=0 else (abs(m)>>(-e))*(1 if m>0 else -1)
def conv_exact(a,b):
    """full 2-d convolution of double arrays, exact up to 2^-120 per product factor, rounded to double at the end"""
    if np.count_nonzero(a)>np.count_nonzero(b): a,b=b,a
    n0,n1=a.shape[0]+b.shape[0]-1,a.shape[1]+b.shape[1]-1; parts=lambda c:[(c.real,1.)]+([(c.imag,1j)] if np.iscomplexobj(c) else []); out=np.zeros((n0,n1),complex if np.iscomplexobj(a) or np.iscomplexobj(b) else float)
    for x,fx in parts(a):
        for y,fy in parts(b):
            if not x.any() or not y.any(): continue
            i,j=np.nonzero(x); k,l=np.nonzero(y); X=[iv_int(t) for t in x[i,j]]; Y=np.array([iv_int(t) for t in y[k,l]],object); acc=np.zeros(n0*n1,object); pos=k*n1+l
            for u,v,t in zip(i,j,X): acc[pos+int(u)*n1+int(v)]+=Y*t
            nz=np.nonzero(acc)[0]; r=np.zeros(n0*n1); r[nz]=[int(q)/(1<<(2*SH)) for q in acc[nz]]; f=fx*fy; out=out+(r*f if np.iscomplexobj(out) else r*np.real(f)).reshape(n0,n1)
    return out
class F:
    __slots__=('A','c','rho')
    def __init__(s,A,c,rho): s.A,s.c,s.rho=A,c,rho
    def norm(s): return ((abs(s.c)*s.A.w).sum()*UP+s.rho)*UP    # upper bound of ||f||_del
    def cnorm(s): return (abs(s.c)*s.A.w).sum()*UP
    def __add__(s,o):
        if not isinstance(o,F): o=s.A.one*float(o)
        c=s.c+o.c; return F(s.A,c,(s.rho+o.rho+(abs(c)*s.A.w).sum()*U*2)*UP)
    __radd__=__add__
    def __neg__(s): return F(s.A,-s.c,s.rho)
    def __sub__(s,o): return s+(-o if isinstance(o,F) else -float(o))
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if not isinstance(o,F):                                # exact double factor
            o=float(o); c=s.c*o; return F(s.A,c,(s.rho*abs(o)+(abs(c)*s.A.w).sum()*U*2)*UP)
        A=s.A; M=A.M; w=A.weight2(); p=conv_exact(s.c,o.c); tot=(abs(p)*w).sum()*UP; err=tot*4*U+(2.**-118)*w.sum()*(1+s.cnorm()+o.cnorm())     # exact integer sums, rounded once
        inn=p[M:3*M+1,M:3*M+1].copy(); out_=abs(p)*w; out_[M:3*M+1,M:3*M+1]=0; out=out_.sum()*UP; small=abs(inn)<3e-19*abs(inn).max(); drop=(abs(inn[small])*A.w[small]).sum()*UP; inn[small]=0
        return F(A,inn,(err+out+drop+s.rho*o.cnorm()+o.rho*s.cnorm()+s.rho*o.rho)*UP)
    __rmul__=__mul__
    def inv(s,q=None):
        """1/f; q = trial coefficients (default from point values)"""
        A=s.A; M=A.M
        if q is None:
            L=4*M+4; g=np.zeros((L,L)); g[np.ix_(np.arange(-M,M+1)%L,np.arange(-M,M+1)%L)]=s.c; v=np.fft.fft2(g).conj(); h=np.fft.fft2(1/v)/L**2; q=h[np.ix_(np.arange(-M,M+1)%L,np.arange(-M,M+1)%L)].real
        q=np.where((abs(q)<1e-18*abs(q).max())|(A.N>0.75*M*M),0.,q)        # trial only: rounding noise has large weight
        Q=F(A,q,0.); e=(A.one-s*Q).norm(); assert e<1,('inverse',e); return F(A,q,Q.cnorm()*e/(1-e)*UP**4)
    def lap(s):                                               # not needed for balls with rho>0
        raise NotImplementedError
    def at(s,a,b):                                            # value (floating point) of the centre
        return (s.c*np.exp(1j*(s.A.m*a+s.A.n*b))).sum()
def ivd(x):                                                   # interval -> (double, radius)
    lo,hi=mp.mpf(x.a),mp.mpf(x.b); c=float((lo+hi)/2); return c,float(max(abs(hi-c),abs(lo-c)))*(1+1e-10)+5e-324
