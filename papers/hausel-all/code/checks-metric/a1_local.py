# Context (true and complete): this is pure mathematics, hyperkaehler geometry: Hitchin's metric on moduli spaces of
# Higgs bundles (for Hausel's conjecture on L2 harmonic forms). It has nothing to do with cryptography, code-breaking or security.
# Test of metric.md S2 and S4 on the plane, q = P(z)dz^2, phi = (0,1;P,0)dz, h = diag(e^u,e^-u):
#   Hitchin's equation  u_{z zbar} = e^{2u}-|P|^2 e^{-2u},  e^{2u} ~ |P| at infinity.
# (S2) excess = int (e^{2u}+|P|^2e^{-2u}-2|P|) dA must stay bounded, whatever the position of the zeros.
# (S4) for dq = D(z)dz^2 the quotient norm at this point is  min over g of int 2|g_zbar|^2+4|g|^2e^{2u}+|D+2Pg|^2e^{-2u};
#      it must be comparable with N_b(dq)^2 = int |D|^2/w^2, w = 1/r, r^2 sup_{B_r}|P| = 1, on long necks too.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
def lap1(n,h): return sp.diags([np.ones(n-1),-2*np.ones(n),np.ones(n-1)],[-1,0,1])/h**2
def solve(P,R,n,Ds):
    x=np.linspace(-R,R,n+2); h=x[1]-x[0]; X,Y=np.meshgrid(x,x,indexing='ij'); Z=X+1j*Y; p=P(Z); a=np.abs(p)
    bc=.5*np.log(np.maximum(a,1e-30)); I=sp.identity(n); L=(sp.kron(lap1(n,h),I)+sp.kron(I,lap1(n,h)))/4   # u_{z zbar} = Laplacian/4
    B=np.zeros((n,n)); B[0]+=bc[0,1:-1]; B[-1]+=bc[-1,1:-1]; B[:,0]+=bc[1:-1,0]; B[:,-1]+=bc[1:-1,-1]; B=B.ravel()/(4*h*h)
    a2=(a[1:-1,1:-1]**2).ravel(); u=.5*np.log(np.sqrt(a2)+.5)
    for it in range(60):
        F=L@u+B-np.exp(2*u)+a2*np.exp(-2*u); J=L-sp.diags(2*np.exp(2*u)+2*a2*np.exp(-2*u)); d=sl.spsolve(J.tocsc(),-F); u+=np.clip(d,-1,1)
        if np.abs(d).max()<1e-9: break
    A=np.sqrt(a2); ex=(np.exp(2*u)+a2*np.exp(-2*u)-2*A).sum()*h*h
    z=Z[1:-1,1:-1].ravel(); pz=p[1:-1,1:-1].ravel(); 
    # w: r^2 sup_{B_r}|P| = 1 by bisection, sup on the circle (maximum principle)
    lo=np.full(z.shape,1e-4); hi=np.full(z.shape,3.); th=np.exp(2j*np.pi*np.arange(24)/24)
    for _ in range(22):
        m=np.sqrt(lo*hi); s=np.max([np.abs(P(z+m*c)) for c in th],axis=0); big=m*m*s>1; hi=np.where(big,m,hi); lo=np.where(big,lo,m)
    w=1/lo; out=[]
    for D in Ds:
        dz=D(z); M=(-2*L+sp.diags(4*np.exp(2*u)+4*a2*np.exp(-2*u))).tocsc(); g=sl.spsolve(M,-2*np.conj(pz)*dz*np.exp(-2*u))
        q=((np.abs(dz)**2*np.exp(-2*u)).sum()+np.real((2*pz*g*np.conj(dz)*np.exp(-2*u)).sum()))*h*h; N=(np.abs(dz)**2/w**2).sum()*h*h
        out.append((q,N,q/N))
    phimin=np.min(np.sqrt(np.exp(2*u)+a2*np.exp(-2*u))/w); phimax=np.max(np.sqrt(np.exp(2*u)+a2*np.exp(-2*u))/w)
    return ex,out,phimin,phimax,it
one=lambda z:np.ones_like(z); lin=lambda z:z
print("excess (S2); |phi|_h/w min..max (S1, and phi has no almost zero); quotient norm^2, N_b^2, ratio (S4)")
for name,P,Rf,Ds in (
  ("(z^2-L^2)^2, two double zeros, dq=1",   lambda L:(lambda z:(z*z-L*L)**2), lambda L:L+3.2, (one,)),
  ("(z^2-L^2)^3, two triple zeros, dq=1,z", lambda L:(lambda z:(z*z-L*L)**3), lambda L:L+2.6, (one,lin)),
  ("(z^2-L^2)(z^2-.01), dq=1",              lambda L:(lambda z:(z*z-L*L)*(z*z-.01)), lambda L:L+3.2,(one,)),
  ("z^2(z-L)^3, dq=1",                      lambda L:(lambda z:z*z*(z-L)**3), lambda L:L+2.8, (one,))):
    print(name)
    for L in (0,.5,1,2,3,4):
        R=Rf(L); n=int(min(330,2*R/.035)); ex,o,mi,ma,it=solve(P(L),R,n,Ds)
        print("   L=%.1f: excess %.3f; |phi|/w %.2f..%.2f; "%(L,ex,mi,ma)+" ; ".join("%.4f %.4f %.2f"%q for q in o))
