# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""Slice forms of the linearised operator in the middle range (proof2.md, Section 3)."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='2'
import sys,time,itertools; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.')); sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../local-model'))
from tball import *
from base import PSI
import scipy.linalg as sl
SCR=__import__('os').environ.get('JSCR',str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/')
NZ=[(i,j,k,l,float(round(PSI[i,j,k,l]))) for i,j,k,l in np.argwhere(abs(PSI)>1e-12)]        # psi has entries 0, +-1
def lag(xi):                                                 # Lagrange polynomials on the nodes xi: coefficients (power, node)
    return np.linalg.inv(np.vander(xi,increasing=True))
class Data:
    def __init__(s,name='mid_data.npz'):
        d=np.load(SCR+name); s.T,s.ed,s.xi,s.F,s.N,s.C=[d[k] for k in ('T','ed','xi','F','N','C')]; s.Ci=lag(s.xi); s.KS,s.KN=int(d['KS']),int(d['KN'])
    def tm(s,Y,k,u,hu,X):                                     # Y: node values (4,...,n0,n0) of element k; cell u +- hu in s-coordinate -> value and d/dt as TM on X
        h=s.ed[k+1]-s.ed[k]; a=np.tensordot(s.Ci,Y,1)          # sum a_p s^p, s = u + hu tau
        c=[a[0]+u*(a[1]+u*(a[2]+u*a[3])), hu*(a[1]+u*(2*a[2]+3*u*a[3])), hu**2*(a[2]+3*u*a[3]), hu**3*a[3]]
        dt=[(a[1]+u*(2*a[2]+3*u*a[3]))/h, hu*(2*a[2]+6*u*a[3])/h, 3*hu**2*a[3]/h]
        return s.pack(c,X),s.pack(dt,X)
    @staticmethod
    def pack(c,X):                                           # list over powers of (...,n0,n0) -> Mat (matrix shape (I,J))
        sh=c[0].shape; m0=(sh[-1]-1)//2; q=X.M-m0; out=np.zeros(sh[:-2]+(X.P+1,X.n,X.n),complex); rho=np.zeros(sh[:-2])
        for p,x in enumerate(c):
            if p<=X.P: out[...,p,q:q+2*m0+1,q:q+2*m0+1]=x
            else: rho=rho+abs(x).sum((-1,-2))
        rho=(rho+1e-13*sum(abs(x).sum((-1,-2)) for x in c))*UP    # rounding in the change of the polynomial basis
        if len(sh)==3: out,rho=out[:,None],rho[:,None]
        return Mat(X,out,rho)
def S3b(B,C):                                                # matrix S_{li} = psi_{ijkl} B_j C_k ; B, C (7,1)
    W=B@C.T; X=B.X; c=np.zeros((7,7)+W.c.shape[2:],complex); r=np.zeros((7,7))
    for i,j,k,l,g in NZ: c[l,i]+=g*W.c[j,k]; r[l,i]+=W.rho[j,k]
    return Mat(X,c,r*UP+1e-14*abs(c).sum((-1,-2,-3)))
def operator(D,k,u,hu,X):
    """d_t + A, A = A^a d_a + A^b d_b + A0 in the frame N (e^t factors removed); also g0 = |V|^2/area-weight (floating, a choice)"""
    y,yt=D.tm(D.F[4*0+3*k:3*k+4],k,u,hu,X); n,nt=D.tm(D.N[3*k:3*k+4],k,u,hu,X)
    dd=lambda m,al:(lambda e:Mat(X,e.c,e.rho+m.rho*(D.KS if m.c.shape[1]==1 else D.KN)*1.16))(Mat(X,m.c,0.).d(al))    # rho here is rounding and the cubic term of a polynomial of degree K
    Ft=y+yt; Fa,Fb=dd(y,0),dd(y,1); Sab,Sbt,Sta=S3b(Fa,Fb),S3b(Fb,Ft),S3b(Ft,Fa); nT=n.T
    M1=nT@(Sab@n); Ma=nT@(Sbt@n); Mb=nT@(Sta@n); M0=M1+nT@(Sab@nt)+nT@(Sbt@dd(n,0))+nT@(Sta@dd(n,1)); Xi,q=M1.inv()
    return dict(y=y,Ft=Ft,Fa=Fa,Fb=Fb,n=n,M1=M1,Aa=Xi@Ma,Ab=Xi@Mb,A0=Xi@M0,q=q)
# ---------------- class of sections: d(g th) = +- C_g d(th)
def mats(C): 
    s=np.sqrt(.75); return [np.where(abs(abs(c)-s)<1e-3,np.sign(c)*s,np.round(2*c)/2) for c in C]
class Cls:
    def __init__(s,C,K,sign,Kmin=-1):
        """orbits of characters with Kmin < |k| <= K; for each an orthonormal basis (coefficients on orbit x 4) of the class"""
        P,Zt,T,R=mats(C); s.orb=[]; w=np.exp(2j*np.pi/3)
        # d(P th): e^{ik.(b,-a-b)} = e^{i(-n a+(m-n) b)} ; T: (b,a) ; R: -k ; zeta: phase w^{m+n}
        gens=[(P,lambda k:(-k[1],k[0]-k[1]),3,1),(T,lambda k:(k[1],k[0]),2,sign),(R,lambda k:(-k[0],-k[1]),2,1)]
        seen=set(); R0=int(1.16*K)+1
        for N in range(0,int(K*K+1e-9)+1):
            for m in range(-R0,R0+1):
                for n in range(-R0,R0+1):
                    if m*m-m*n+n*n!=N or N<=Kmin*abs(Kmin) or (m,n) in seen or (m+n)%3: continue
                    o=[(m,n)]
                    for q in o:
                        for _,f,_,_ in gens:
                            if f(q) not in o: o.append(f(q))
                    seen.update(o); ix={q:i for i,q in enumerate(o)}; tot=np.eye(4*len(o))
                    for Cg,f,r,sg in gens:                    # (Q d)(th) = sg C^{-1} d(g th)
                        Q=np.zeros((4*len(o),)*2); Ci=np.linalg.inv(Cg)*sg
                        for q in o: Q[4*ix[f(q)]:4*ix[f(q)]+4,4*ix[q]:4*ix[q]+4]+=Ci
                        A=np.eye(4*len(o)); B=A
                        for _ in range(r-1): B=B@Q; A=A+B
                        tot=(A/r)@tot
                    # real fields: d_{-k} = conj d_k ; the class matrices are real: split into real and imaginary part vectors
                    J=np.zeros((4*len(o),)*2)
                    for q in o: J[4*ix[(-q[0],-q[1])]:4*ix[(-q[0],-q[1])]+4,4*ix[q]:4*ix[q]+4]=np.eye(4)
                    V,sv,_=np.linalg.svd(tot); r=int((sv>.5).sum())
                    if r==0: continue
                    V=V[:,:r]; ev,W=np.linalg.eigh(V.T@J@V); V=(V@W)*np.where(ev>0,1,1j); assert abs(abs(ev)-1).max()<1e-12
                    s.orb.append((N,np.array(o),V))
        s.dim=sum(o[2].shape[1] for o in s.orb); s.N=np.concatenate([[o[0]]*o[2].shape[1] for o in s.orb]).astype(float)
        s.k=np.concatenate([o[1] for o in s.orb]); s.start=np.cumsum([0]+[len(o[1]) for o in s.orb])
        s.V=np.zeros((len(s.k),4,s.dim),complex); j=0
        for o,a in zip(s.orb,s.start): s.V[a:a+len(o[1]),:,j:j+o[2].shape[1]]=o[2].reshape(len(o[1]),4,-1); j+=o[2].shape[1]
def assemble(X,co,L,R):
    """matrix of the form  int P^{al be} d_al d . d_be d' + sym(d . b^be d_be d') + sym(d . e d')  between classes L and R (mean over the torus);
    co = dict(P=[[4x4 coefficient arrays]], b=[..], e=..) of arrays (4,4,n,n); uses the invariance: one representative of every orbit of L"""
    M=X.M; reps=L.start[:-1]; kl=L.k[reps]; w=np.array([len(o[1]) for o in L.orb],float); kr=R.k
    dm=kl[:,None,0]-kr[None,:,0]; dn=kl[:,None,1]-kr[None,:,1]; ok=(abs(dm)<=M)&(abs(dn)<=M); a,b=np.where(ok,dm+M,0),np.where(ok,dn+M,0)
    g=lambda f:f[:,:,a,b]*ok
    Q=g(co['e'])/2+np.swapaxes(g(np.swapaxes(co['e'],0,1)),0,0)/2
    for al in (0,1):
        for be in (0,1): Q=Q+kl[None,None,:,None,al]*kr[None,None,None,:,be]*g(co['P'][al][be])
        Q=Q+.5j*kr[None,None,None,:,al]*g(co['b'][al])-.5j*kl[None,None,:,None,al]*g(np.swapaxes(co['b'][al],0,1))
    t=np.einsum('ijkl,ljv->ikv',Q,R.V); out=np.zeros((L.dim,R.dim)); 
    out=np.einsum('kiu,ikv,k->uv',np.conj(L.V[reps]),t,w); return out.real if True else out
def natural(o,X,gam,KZ):
    """floating choice of g and Z at one time (tau = 0): natural symmetric part; truncated at |k| <= KZ"""
    v=lambda m:m.v[:,:,0]; F=[v(o[k])[:,0] for k in ('Ft','Fa','Fb')]; Gm=np.einsum('ixy...,jxy...->ij...',np.array(F).transpose(0,1,2,3)[:, :].reshape(3,7,X.L,X.L).transpose(1,0,2,3).reshape(7,3,X.L,X.L).transpose(1,0,2,3),0*0+np.array(F)) if False else np.einsum('ikxy,jkxy->ijxy',np.array(F),np.array(F))
    ar=np.sqrt(np.linalg.det(np.moveaxis(Gm,(0,1),(-2,-1)))); aab2=Gm[1,1]*Gm[2,2]-Gm[1,2]**2; g=aab2/ar
    tr=lambda f:X.coef(f)*(X.N<=KZ*KZ); val=lambda c:X.vals(c); d=lambda c,al:c*1j*(X.m if al==0 else X.k)
    gc=tr(g); Z=[];sy=0
    for al,n in ((0,'Aa'),(1,'Ab')):
        L=tr(v(o[n])*g); Z.append((L-np.swapaxes(L,0,1))/2); s=(L+np.swapaxes(L,0,1))/2; sy=sy-d(s,al)/2
    L=tr((v(o['A0'])+(gam-1)*np.eye(4)[:,:,None,None])*g); Zs=(L+np.swapaxes(L,0,1))/2+(sy+np.swapaxes(sy,0,1))/2
    return gc,np.array(Z),Zs
