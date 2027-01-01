# Context (true and complete): this is pure mathematics, hyperkaehler geometry: Hitchin's metric on moduli spaces of
# Higgs bundles (for Hausel's conjecture on L2 harmonic forms). It has nothing to do with cryptography, code-breaking or security.
# Test of the principle of metric.md, section 11: a core sees the rest of the curve only through the normal form of q on the neck.
# q = (z^2-L^2)^2dz^2 on the plane. Near z = L the normal coordinate is X, X^2/2 = int_L^z(z^2-L^2)dz, X = (z-L)(2(z+2L)/3)^{1/2}, q = X^2dX^2.
# Claim: e^{2u}(z=L) |dz/dX|^2 -> e^{2U(0)}, U = radial solution for q = X^2dX^2; error exponentially small in the flat distance 4L^3/3.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from scipy.integrate import solve_bvp
def lap1(n,h): return sp.diags([np.ones(n-1),-2*np.ones(n),np.ones(n-1)],[-1,0,1])/h**2
def at_zero(L,k):                       # value of 2u at z=L; mesh h = scale of the core/k; quarter plane x>0,y>0 by symmetry (Neumann)
    h=L/round(L*k*np.sqrt(2*L)); nx=int((L+2.6/np.sqrt(L))/h); ny=int(2.6/np.sqrt(L)/h)
    x=np.arange(nx+1)*h; y=np.arange(ny+1)*h; X,Y=np.meshgrid(x,y,indexing='ij'); a=np.abs((X+1j*Y)**2-L*L)**2
    def one(n): A=lap1(n+1,h).tolil(); A[0,1]=2/h**2; return A.tocsr()[:n,:n]
    I=sp.identity; Lp=(sp.kron(one(nx),I(ny))+sp.kron(I(nx),one(ny)))/4
    b=.5*np.log(np.maximum(a,1e-300)); B=np.zeros((nx,ny)); B[-1]+=b[nx,:ny]; B[:,-1]+=b[:nx,ny]; B=B.ravel()/(4*h*h)
    a2=(a[:nx,:ny]**2).ravel(); u=.5*np.log(np.sqrt(a2)+.5*L)
    for it in range(80):
        F=Lp@u+B-np.exp(2*u)+a2*np.exp(-2*u); d=sl.spsolve((Lp-sp.diags(2*np.exp(2*u)+2*a2*np.exp(-2*u))).tocsc(),-F); u+=np.clip(d,-1,1)
        if np.abs(d).max()<1e-10: break
    return 2*u.reshape(nx,ny)[int(round(L/h)),0]
# radial: U''+U'/r = 4(e^{2U}-r^4 e^{-2U}), U = log r at infinity
def f(r,Y): return np.vstack([Y[1],-Y[1]/r+4*(np.exp(2*Y[0])-r**4*np.exp(-2*Y[0]))])
r0,R=1e-3,4.; r=np.linspace(r0,R,4000)
s=solve_bvp(f,lambda a,b:np.array([a[1],b[0]-np.log(R)]),r,np.vstack([.5*np.log(r**2+.4),r/(r**2+.4)]),tol=1e-9,max_nodes=200000)
U0=2*s.y[0,0]; print("radial solution: status",s.status,"2U(0) = %.6f"%U0)
print("  L   flat distance   2u(L)-log(2L)-2U(0)  (h, h/2, extrapolated)")
for L in (.8,1.,1.2,1.5,2.,2.5):
    v=[at_zero(L,k)-np.log(2*L)-U0 for k in (16,32)]
    print(" %.1f    %6.2f        %+.5f  %+.5f  %+.6f"%(L,4*L**3/3,v[0],v[1],(4*v[1]-v[0])/3))
