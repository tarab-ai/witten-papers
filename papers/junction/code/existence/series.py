# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""FLOATING POINT.  The expansion at infinity  F = e^t sum_j eps^j f_j ,  f_j on T^2 smooth, horizontal for even j, vertical for odd j, f_0 = n, f_1 = psi,
eps = e^{(lam-1)t}: order by order (f_{2i}, f_{2i+1}) solves one elliptic system on T^2 (proof3.md, Section 1).
Writes series.npz: coefficients f_j (7, 2M+1, 2M+1).     usage: python series.py  J  K  e_index"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mid import *
from outer_cert import FL,Hor,Ver,LAMR,EPS
LAM=0.56970062421587819;                       # centre of the enclosure of outer_hp.py
mu=lambda j:1+j*(LAM-1)
def base_fields(M1,name='outer_hp.npz'):
    o=np.load(SCR+name); M=int(o['M']); s3=np.sqrt(3); w=np.exp(2j*np.pi/3); cf=lambda c:np.conj(c[::-1,::-1])
    def seven(z,v,h):
        ww=cf(v[::-1,::-1]); T=[(z+v+ww)/s3,(z+w*v+ww/w)/s3,(z+v/w+w*ww)/s3]; out=[]
        for t in T: out+=[(t+cf(t))/2,(t-cf(t))/2j]
        return np.array(out+[(h+cf(h))/2])
    cut=lambda x:x[:,M-M1:M+M1+1][:,:,M-M1:M+M1+1] if M>=M1 else np.pad(x,((0,0),(M1-M,M1-M),(M1-M,M1-M)))
    return cut(seven(o["z"],0*o["vb"],-o["h"])),cut(seven(0*o["z"],o["vb"],0*o["h"]))
class Pts:
    """values and orthonormal conformal derivatives at points (a,b)"""
    def __init__(s,A,B): s.A,s.B=A,B
    def __call__(s,c,der=(0,)):
        m=(c.shape[-1]-1)//2; r=np.arange(-m,m+1); Ea,Eb=np.exp(1j*np.outer(s.A,r)),np.exp(1j*np.outer(s.B,r)); out=[]
        for k in der:
            f=1. if k==0 else (1j*(r[:,None]-r[None,:]/2) if k==1 else 1j*np.sqrt(.75)*np.broadcast_to(r[None,:],c.shape[-2:])); x=np.einsum('...ij,pj->...ip',c*f,Eb,optimize=True); out.append(np.einsum('...ip,pi->...p',x,Ea,optimize=True).real)
        return out if len(out)>1 else out[0]
def form(P4,a,b,c): return np.einsum('ijkl,ip,jp,kp->lp',P4,a,b,c,optimize=True)
def Kseries(f,pt,jmax):
    """coefficients K_j (7,points), j <= jmax, of psi(F_t,F_1,F_2,.)"""
    V=[pt(x,(0,1,2)) for x in f]; n=len(f); K=np.zeros((jmax+1,)+V[0][0].shape)
    for a in range(n):
        for b in range(n):
            if a+b>jmax: continue
            w=np.einsum('ijkl,ip,jp->klp',PSI,mu(a)*V[a][0],V[b][1],optimize=True)
            for c in range(min(n,jmax-a-b+1)): K[a+b+c]+=np.einsum('klp,kp->lp',w,V[c][2])
    return K
def mul(N,d,M):                                             # N (7,4,box) d (4,box) -> (7,box M)
    L=3*(M+(N.shape[-1]-1)//2)//2*2+2; r=lambda c:np.arange(-((c.shape[-1]-1)//2),(c.shape[-1]-1)//2+1); E=lambda c:np.exp(2j*np.pi*np.outer(np.arange(L),r(c))/L); v=lambda c:(E(c)@c@E(c).T).real
    p=np.einsum('ijxy,jxy->ixy',v(N),v(d)); q=np.arange(-M,M+1); Ei=np.exp(-2j*np.pi*np.outer(q,np.arange(L))/L)/L; return Ei@p@Ei.T
if __name__=='__main__':
    J,K=int(sys.argv[1]),int(sys.argv[2]); te=float(sys.argv[3]); D=Data('mid_data20.npz'); k=int(np.argmin(abs(D.T-te))); e=EPS*np.exp((LAM-1)*D.T[k]); N=D.N[k]; MB=48
    rng=np.random.default_rng(1); np_=int(1.6*(464*(K/34)**2)); A=rng.uniform(0,2*np.pi,np_); B=rng.uniform(0,2*np.pi,np_); A[:np_//6]=rng.normal(0,.25,np_//6); B[:np_//6]=rng.normal(0,.25,np_//6); pt=Pts(A,B)
    f=list(base_fields(MB)); C=Cls(D.C,K,1); print('slope of the frame %.3f, unknowns %d, points %d'%(e,C.dim,np_),flush=True)
    Nn,N1,N2=pt(N,(0,1,2)); n,n1,n2=pt(f[0],(0,1,2)); p,p1,p2=pt(f[1],(0,1,2)); Ft,F1,F2=n+LAM*e*p,n1+e*p1,n2+e*p2
    ph=np.exp(1j*(np.outer(A,C.k[:,0])+np.outer(B,C.k[:,1]))); q1,q2=1j*(C.k[:,0]-C.k[:,1]/2),1j*np.sqrt(.75)*C.k[:,1]; ev=lambda q:np.einsum('pk,kiu->piu',ph*q,C.V,optimize=True).real; d0,d1,d2=ev(np.ones(len(C.k))),ev(q1),ev(q2)
    # FL(x,F1,F2,T)=.. : 7x7 matrices contracted
    St=np.einsum('ijkl,jp,kp->lip',FL,F1,F2,optimize=True); S1=np.einsum('ijkl,ip,kp->ljp',FL,Ft,F2,optimize=True); S2=np.einsum('ijkl,ip,jp->lkp',FL,Ft,F1,optimize=True); T=Nn
    tn=lambda S,n_:np.einsum('ajp,abp,bip->pji',T,S,n_,optimize=True); Hn,Vn=np.einsum('ij,jkp->ikp',Hor,Nn),np.einsum('ij,jkp->ikp',Ver,Nn)
    a1,a2,b0,bh,bv=tn(S1,Nn),tn(S2,Nn),tn(S1,N1)+tn(S2,N2),tn(St,Hn),tn(St,Vn); wt=1.
    base=np.einsum('pji,piu->pju',a1,d1,optimize=True)+np.einsum('pji,piu->pju',a2,d2,optimize=True)+np.einsum('pji,piu->pju',b0,d0,optimize=True); mh=np.einsum('pji,piu->pju',bh,d0,optimize=True); mv=np.einsum('pji,piu->pju',bv,d0,optimize=True)
    for i in range(1,J+1):
        Ks=Kseries(f,pt,2*i+2); R=np.einsum('lp,ljp->pj',Ks[2*i+1],np.einsum('ij,jkp->ikp',Ver,T))+e*np.einsum('lp,ljp->pj',Ks[2*i+2],np.einsum('ij,jkp->ikp',Hor,T)); chk=abs(np.einsum('lp,lp->p',Ks[2*i+2],n1)+np.einsum('lp,lp->p',Ks[2*i+1],p1)).max()
        Mx=(base+mu(2*i)*mh+mu(2*i+1)*mv).reshape(4*np_,-1)/e; sc=1/np.sqrt(1+C.N); s,res,rk,sv=np.linalg.lstsq(Mx*sc,-R.reshape(-1),rcond=1e-13); s=s*sc
        r=(Mx@s+R.reshape(-1)); m1=int(np.ceil(1.1548*K)); d=np.zeros((4,2*m1+1,2*m1+1),complex); np.add.at(d,(slice(None),C.k[:,0]+m1,C.k[:,1]+m1),(C.V@s).T); Fh=mul(N,d,MB); h=np.einsum('ij,jxy->ixy',Hor,Fh); v=np.einsum('ij,jxy->ixy',Ver,Fh)/e; f+=[h,v]
        r0=np.arange(-MB,MB+1); a,b=np.meshgrid(r0,r0,indexing='ij'); kk=np.sqrt(a*a-a*b+b*b); tl=[max(abs(x)[:,kk>=q].max() for x in (h,v)) for q in (10,20,30,40)]; K2=Kseries(f,pt,2*i+2)
        print('order %d,%d: rate %.4f  |rhs| %.2e  residual max %.1e  cond %.1e  identity %.1e | sup h %.3f sup psi %.3f | coefficients beyond 10,20,30,40: %s | new K_%d %.1e K_%d %.1e'%(2*i,2*i+1,mu(2*i+1),abs(R).max(),abs(r).max(),sv[0]/sv[-1],chk,np.sqrt((pt(h)**2).sum(0)).max(),np.sqrt((pt(v)**2).sum(0)).max(),' '.join('%.0e'%x for x in tl),2*i+1,abs(K2[2*i+1]).max(),2*i+2,abs(K2[2*i+2]).max()),flush=True)
    np.savez(SCR+'series.npz',f=np.array(f),lam=LAM,EPS=EPS)
