# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""Rigorous arithmetic with matrices of real functions f(tau,theta), |tau| <= 1, theta in T^2.  An entry is a pair (c, rho):
  c[p,m,n], p = 0..P, |m|,|n| <= M: exact doubles;   sup_{|tau|<=1} || f(tau,.) - sum_p tau^p sum c[p,m,n] e^{i(m a+n b)} || <= rho,
with ||g|| = sum |g_k| (so |g| <= ||g|| pointwise; a Banach algebra).
Products: values on an L x L grid, L >= 3M+1 (no aliasing on the kept box), by two matrix multiplications with the table e^{i m a_j}.
 Rounding (standard model, any order of summation): a computed product of complex matrices A B with inner dimension n has an error D with
 |D| <= gam |A||B| entrywise, gam(n) = 2 sqrt2 (n+8) u (the 8 covers the error 2u of the table entries), so ||D||_F <= gam ||A||_F ||B||_F.
 E (L x n) has ||E||_2 = sqrt L, ||E||_F = sqrt(L n).  Hence for the values v = E c E^T:  root mean square of the error over the grid
 <= 2.1 gam(n) sqrt n ||c||_2 ;  and for the coefficients of grid values w: (sum |error|^2)^(1/2) <= 2.1 gam(L) sqrt n max|w|.  By Parseval and Cauchy
 (n^2 coefficients) the error of a product x y in the norm ||.|| is <= n [ |dx| max|y| + max|x| |dy| + small + 2.1 gam(L) sqrt n max|x| max|y| ]. Truncation: the part of the product outside the box is <= sum_{r+s>M} X_r Y_s, X_r = sum of |c| over max(|m|,|n|) = r.
 Powers tau^p, p > P, go into rho.  Norms are multiplied by UP = 1 + 1e-11 (more than 10^4 roundings)."""
import numpy as np
U=2.**-53; UP=1+1e-11
class Ctx:
    def __init__(s,M,P,L=None):
        s.M,s.P=M,P; s.L=L or 3*M+1; assert s.L>=3*M+1; r=np.arange(-M,M+1); s.r=r; s.n=2*M+1
        s.E=np.exp(2j*np.pi*((np.outer(np.arange(s.L),r))%s.L)/s.L); s.Ei=np.conj(s.E).T/s.L
        s.m,s.k=np.meshgrid(r,r,indexing='ij'); s.ring=np.maximum(abs(s.m),abs(s.k)); s.gn=2.1*2*np.sqrt(2)*(s.n+8)*U*np.sqrt(s.n); s.gL=2.1*2*np.sqrt(2)*(s.L+8)*U*np.sqrt(s.n); s.N=s.m**2-s.m*s.k+s.k**2
    def vals(s,c): return (s.E@c@s.E.T).real
    def coef(s,v): return s.Ei@v@s.Ei.T
    def rings(s,c):                                          # (...,P+1,n,n) -> (...,M+1) sums over p
        a=abs(c).sum(-3); return np.stack([a[...,s.ring==q].sum(-1) for q in range(s.M+1)],-1)*UP
class Mat:                                                   # matrix (i,j) of functions
    __slots__=('X','c','rho','_v','_r','_m')
    def __init__(s,X,c,rho): s.X=X; s.c=c; s.rho=np.broadcast_to(np.asarray(rho,float),c.shape[:2]).copy(); s._v=s._r=s._m=None
    @property
    def v(s):
        if s._v is None: s._v=s.X.vals(s.c)
        return s._v
    @property
    def rg(s):
        if s._r is None: s._r=s.X.rings(s.c)
        return s._r
    @property
    def mx(s):                                               # (sum over p of max|value on the grid|, sum over p of the rms error of the computed values)
        if s._m is None: e=np.sqrt((abs(s.c)**2).sum((-1,-2))).sum(-1)*s.X.gn*UP; s._m=(abs(s.v).max((-1,-2)).sum(-1)*UP,e)
        return s._m
    def norm(s): return (s.rg.sum(-1)+s.rho)*UP              # entrywise bound of the sup over tau of the norm
    @property
    def T(s): return Mat(s.X,np.swapaxes(s.c,0,1),s.rho.T)
    def __add__(s,o): c=s.c+o.c; return Mat(s.X,c,(s.rho+o.rho+2*U*abs(c).sum((-1,-2,-3)))*UP)
    def __neg__(s): return Mat(s.X,-s.c,s.rho)
    def __sub__(s,o): return s+(-o)
    def scale(s,x): c=s.c*x; return Mat(s.X,c,(abs(x)*s.rho+2*U*abs(c).sum((-1,-2,-3)))*UP)
    def __matmul__(s,o):
        X=s.X; P=X.P; a,b=s.v,o.v; I,K,J=a.shape[0],a.shape[1],b.shape[1]; out=np.zeros((I,J,P+1,X.n,X.n),complex); rho=np.zeros((I,J))
        for q in range(2*P+1):
            w=0
            for p in range(max(0,q-P),min(P,q)+1): w=w+np.einsum('ikxy,kjxy->ijxy',a[:,:,p],b[:,:,q-p])
            if q<=P: out[:,:,q]=X.coef(w)
            else: rho+=abs(X.coef(w)).sum((-1,-2))
        na,nb=s.rg.sum(-1),o.rg.sum(-1); (ma,ea),(mb,eb)=s.mx,o.mx; cum=np.concatenate([np.zeros(o.rg.shape[:2]+(1,)),np.cumsum(o.rg[...,::-1],-1)],-1)   # cum[q] = sum of the q outermost rings
        tail=np.einsum('ikr,kjr->ij',s.rg,cum[...,:X.M+1])   # r + s > M  <=>  s > M - r : the r outermost rings
        rho=(rho+tail+X.n*(ea@(mb+X.L*eb)+(ma+X.L*ea)@eb+(X.gL+(K*(P+1)+4)*4*U)*(ma@mb))+na@o.rho+s.rho@nb+s.rho@o.rho)*UP
        return Mat(X,out,rho)
    def mulf(s,f): return Mat.__matmul__(s,Mat.eye(s.X,s.c.shape[1],f))   # times a scalar function f (1x1 Mat)
    @staticmethod
    def eye(X,n,f=None):
        c=np.zeros((n,n,X.P+1,X.n,X.n),complex); rho=np.zeros((n,n))
        for i in range(n):
            if f is None: c[i,i,0,X.M,X.M]=1
            else: c[i,i]=f.c[0,0]; rho[i,i]=f.rho[0,0]
        return Mat(X,c,rho)
    def d(s,al):                                             # derivative of an exact element (rho = 0)
        assert s.rho.max()==0; return Mat(s.X,s.c*(1j*(s.X.m if al==0 else s.X.k)),4*U*(abs(s.c)*s.X.ring).sum((-1,-2,-3)))
    strict=True
    def inv(s):                                              # inverse of a square matrix: Y (1 - e)^{-1}, e = 1 - S Y
        X=s.X; n=s.c.shape[0]; P=X.P; V=np.moveaxis(s.v,(0,1),(-2,-1)); W=np.linalg.inv(V[0]); Y=[W]
        for p in range(1,P+1):
            acc=0
            for q in range(1,p+1): acc=acc+V[q]@Y[p-q]
            Y.append(-W@acc)
        y=np.moveaxis(X.coef(np.moveaxis(np.stack(Y),(-2,-1),(1,2))),0,2); y=(y+np.conj(y[...,::-1,::-1]))/2; Y=Mat(X,y,0.)
        e=Mat.eye(X,n)-s@Y; ne=e.norm(); q=ne.sum(1).max()*UP; assert q<1 or not Mat.strict,("inverse",q)
        ny=Y.norm(); return Mat(X,y,ny@(ne@(np.eye(n)+np.full((n,n),q/(1-q))))*UP),q     # S^{-1} = Y + Y e (1 + e + ..)

# ---------------- pointwise bounds of trigonometric polynomials (for residuals)
class Val:
    """matrix of functions f(tau,theta), theta in a set of grid points: values v (I,J,P+1,points) of the tau-coefficients p <= P and a bound err (I,J) of
    everything else at every point (powers p > P with |tau| <= 1, radii, rounding: a sum of n products has error <= (n+2) u sum|x||y|)"""
    __slots__=('v','err','mx')
    def __init__(s,v,err): s.v=v; s.err=np.broadcast_to(np.asarray(err,float),v.shape[:2]).copy(); s.mx=abs(v).max(-1)
    @property
    def T(s): return Val(np.swapaxes(s.v,0,1),s.err.T)
    def __add__(s,o): v=s.v+o.v; return Val(v,(s.err+o.err+4*U*abs(v).max(-1).sum(-1))*UP)
    def __sub__(s,o): return s+Val(-o.v,o.err)
    def __matmul__(s,o):
        P=s.v.shape[2]-1; v=np.zeros((s.v.shape[0],o.v.shape[1])+s.v.shape[2:])
        for q in range(P+1):
            for p in range(q+1): v[:,:,q]+=np.einsum('ikx,kjx->ijx',s.v[:,:,p],o.v[:,:,q-p])
        a,b=s.mx.sum(-1),o.mx.sum(-1); hi=sum(s.mx[:,:,p]@o.mx[:,:,q] for p in range(P+1) for q in range(P+1) if p+q>P)
        return Val(v,(hi+(s.v.shape[1]*(P+1)+4)*2*U*(a@b)+a@o.err+s.err@b+s.err@o.err)*UP)
def trim(m,M0):                                              # exact element with support in |m|,|n| <= M0 -> smaller box
    M=m.X.M; q=M-M0; c=m.c[...,q:q+2*M0+1,q:q+2*M0+1]; assert abs(m.c).sum()-abs(c).sum()<=1e-12*abs(c).sum(); return c,m.rho+(abs(m.c).sum((-1,-2,-3))-abs(c).sum((-1,-2,-3)))+1e-14*abs(c).sum((-1,-2,-3))
def values(c,rho,L,cols,der=None):
    """values on the points (2 pi i/L, 2 pi j/L), all i, j in cols, of the element with coefficients c (box M0); der = 0, 1: derivative"""
    M0=(c.shape[-1]-1)//2; r=np.arange(-M0,M0+1)
    if der is not None: c=c*(1j*(r[:,None] if der==0 else r[None,:])); rho=rho*1.16*M0            # rho: polynomial of the same degree (Bernstein)
    a=np.exp(2j*np.pi*(np.outer(np.arange(L),r)%L)/L); b=np.exp(2j*np.pi*(np.outer(cols,r)%L)/L); v=(a@c@b.T).real; n=len(r)
    return Val(v.reshape(v.shape[:-2]+(-1,)),rho+2.1*2*np.sqrt(2)*2*(n+8)*U*abs(c).sum((-1,-2,-3)))
