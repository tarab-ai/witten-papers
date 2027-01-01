# Context (true and complete): mathematics, moduli spaces of SU(2) monopoles on R^3 (Sen's conjecture): test of the cluster charts of result.md, section 4, on exact Nahm data, k = 3 = 2 + 1. Nothing here concerns cryptography or security.
# usage: python -I k3_clusters.py <this directory> <type of the pair's axis e1: ds | cs | ns> <moduli m, comma separated> <X, comma separated>
# The pair has axes of type ns, ds, cs (Nahm data f_i = kappa*(ns,ds,cs)); its centre is at -X/2 e1, the third monopole at X e1, s = 1.5 X.
# Units: |Phi| -> 1, |tangent|^2 = int_0^2 -tr(t.t); a cluster of charge k with velocity u has 2k|u|^2; 4 x this = the usual units of the Atiyah-Hitchin metric.
import sys; sys.path.insert(0,sys.argv[1])
from nahm import *
from scipy.special import ellipk
from scipy.optimize import least_squares
import itertools
S3=N(3); S2=N(2); Z3=np.zeros((3,3,3))
def cubic(c1,c2):
    O=np.zeros((3,3,3))
    def add(m,v):
        P=set(itertools.permutations(m))
        for p in P: O[p]+=v/len(P)
    add((1,1,1),c1); add((1,0,0),-1.5*c1+c2); add((1,2,2),-1.5*c1-c2)
    return O
words=[(0,1,2),(0,0,1,2),(1,1,2,0),(2,2,0,1),(0,1,1,2,1),(0,0,1,2,2),(1,1,0,2,2),(0,0,2,1,1),(0,1,0,1,2,2),(0,0,0,1,1,2),(1,1,1,0,0,2),(2,2,2,0,0,1)]
ns=[np.array([1+z*z,1j*(1-z*z),-2j*z]) for z in (0.0,0.6,1.0,0.5j,1.7,1.3j)]
def T1(y):
    Q=np.diag([y[0],y[1],-y[0]-y[1]]); c,t0,r=S3.flow(Q,cubic(y[2],y[3])); return S3.mat(r.y[:,-1].reshape(3,8))
_rg=np.random.default_rng(7); COMB=[(_rg.normal(size=3),_rg.normal(size=3)) for _ in range(6)]
def odd(T):
    """odd invariants tr(w)-tr(w reversed): the words above and tr(A^2 B^2 A B)-tr(B A B^2 A^2) for general combinations A, B"""
    sc=np.sqrt(sum(np.linalg.norm(t)**2 for t in T)); o=[]; T=T/sc
    for w in words:
        P=np.eye(3,dtype=complex); R=np.eye(3,dtype=complex)
        for i in w: P=P@T[i]
        for i in w[::-1]: R=R@T[i]
        d=np.trace(P)-np.trace(R); o+=[d.real,d.imag]
    for a,b in COMB:
        A=np.einsum('i,iab->ab',a,T); B=np.einsum('i,iab->ab',b,T); d=np.trace(A@A@B@B@A@B)-np.trace(B@A@B@B@A@A); o+=[d.real,d.imag]
    return np.array(o)
def coefs(T):
    return [-0.5*np.trace(np.einsum('i,iab->ab',n,T)@np.einsum('i,iab->ab',n,T)) for n in ns],[np.linalg.det(np.einsum('i,iab->ab',n,T)) for n in ns]
def res(v,a2,a3):
    o=[]
    for n,u,w in zip(ns,a2,a3):
        AP=1j*n[1]*v[0]; q=0.25*(-v[1]*n[1]**2-v[2]*n[2]**2)
        for d in (q-0.75*AP**2-u, AP**3/4+q*AP-w): o+=[d.real,d.imag]
    return np.array(o)
def cv(T,v0):
    a=coefs(T); r=least_squares(res,v0,args=a,xtol=1e-14,ftol=1e-14,gtol=1e-14); return r.x,np.sqrt(2*r.cost)
def lin():
    M=[]
    for e in np.eye(4)*0.05:
        T=T1(e); a,b=coefs(T); M.append(np.concatenate([np.real(a),np.imag(a),np.real(b),np.imag(b)])/0.05)
    return np.array(M).T
L=lin()
def y_from(X,v1,v2):
    a=[];b=[]
    for n in ns:
        AP=1j*n[1]*X; q=0.25*(-v1*n[1]**2-v2*n[2]**2); a.append(q-0.75*AP**2); b.append(AP**3/4+q*AP)
    t=np.concatenate([np.real(a),np.imag(a),np.real(b),np.imag(b)]); y=np.linalg.lstsq(L,t,rcond=None)[0]; return y,np.abs(L@y-t).max()
ORD=dict(ds=('ns','ds','cs'),cs=('ns','cs','ds'),ns=('ds','ns','cs'))[sys.argv[2]]
def sq(m): return dict(ns=1.0,ds=1.0-m,cs=0.0)            # f^2/kappa^2 up to a common constant: ns^2-cs^2=1, ns^2-ds^2=m
def qs(m): K=ellipk(m); return {'ns':K*K/6*(1+m),'ds':K*K/6*(1-2*m),'cs':K*K/6*(m-2)}
print('axis e1 of the pair:',sys.argv[2])
print('     s   m       d=2K   | max|odd inv.| | kappa/K(m)-1/(1-1/2s) | |X_e1|^2  product(s=inf)  with 1/s | s(dev.product)  s^2(dev. with 1/s)')
for m in [float(z) for z in sys.argv[3].split(',')]:
    for X in [float(z) for z in sys.argv[4].split(',')]:
        s=1.5*X; mu=1-1/(2*s); kap=ellipk(m)/mu; f=sq(m); v=np.array([X,kap**2*(f[ORD[0]]-f[ORD[1]]),kap**2*(f[ORD[0]]-f[ORD[2]])]); y0,_=y_from(*v)
        def F(z):
            T=T1(z); w,_=cv(T,v); return np.concatenate([1e6*odd(T),[w[0]-X,((w[2]-w[1])-(v[2]-v[1]))/10]])
        r=least_squares(F,y0,x_scale=np.maximum(np.abs(y0),0.05),xtol=1e-11,ftol=1e-14,gtol=1e-14,max_nfev=25); T=T1(r.x)
        G,sv,un=symgauge(T); o=np.abs(odd(T)).max(); sym=max(np.abs(G@t@G.conj().T-(G@t@G.conj().T).T).max() for t in T)
        if sym>3e-4: print('%7.2f %.4f  no monopole found: max|odd| %.1e, defect of the symmetric gauge %.1e'%(s,m,o,sym),flush=True); continue
        w,_=cv(T,v); F2={ORD[0]:0.0,ORD[1]:-w[1],ORD[2]:-w[2]}; k2=F2['ns']-F2['cs']; mm=(F2['ns']-F2['ds'])/k2; s=1.5*w[0]
        n=S3.rotnorm(np.diag([r.x[0],r.x[1],-r.x[0]-r.x[1]]),cubic(r.x[2],r.x[3]),np.eye(3)[1],G)[0]
        q=qs(mm); q=-np.diag([q[t] for t in ORD]); c,t0,rr=S2.flow(q,Z3); G2=symgauge(S2.mat(rr.y[:,-1].reshape(3,3)))[0]; ah=S2.rotnorm(q,Z3,np.eye(3)[1],G2)[0]
        p=ah+3; p1=ah/(1-1/(2*s))+3+4.5/s
        print('%7.3f %.4f %7.3f | %.0e | %9.2e | %10.6f %10.6f %10.6f | %8.3f %8.3f'%(s,mm,2*ellipk(mm),o,np.sqrt(k2)/ellipk(mm)-1/(1-1/(2*s)),n,p,p1,(n-p)*s,(n-p1)*s*s),flush=True)
