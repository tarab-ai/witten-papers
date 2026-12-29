# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). It has nothing to do with cryptography,
# code-breaking or security.
# Referee's test of "int f w_gl^2 = 0" and of E(chi v) = (chi-chi^2)e(v) (genus2-metric.md 2.4), from the glued form itself:
# w_gl = w_sf+dd^c(chi(|Z|)v), one centre x = 1/2, V0 = 1-(1/2pi)log|Z|, h = finite sum of modes (each mode is exact).
import numpy as np
from scipy.special import kv
M=6; m=np.arange(1,M+1)[:,None,None]; wm=2*np.pi*m
V0=lambda r:1-np.log(r)/(2*np.pi)
def amp(r): return kv(0,wm*r)/np.pi/wm**2
def oscA(A,x):
    t=wm*(x-.5); c,s_=np.cos(t),np.sin(t); return (A*c).sum(0),(-A*wm*s_).sum(0),(-A*wm**2*c).sum(0)
def osc(r,x): return oscA(amp(r),x)
def cutoff(s):
    s=np.clip(s,1e-9,1-1e-9); a=np.exp(-1/(1-s)); b=np.exp(-1/s); return a/(a+b)
r0,r1=.12,.6
def v(r,y):
    A=amp(r); lam=1/V0(r); xs=-lam*y; x=xs.copy()
    for _ in range(12):
        h,h1,h2=oscA(A,x); dx=(x-lam*h1-xs)/(1-lam*h2); x=x-dx
    assert abs(dx).max()<1e-13
    h,h1,h2=oscA(A,x); return h-lam*h1**2/2
def K(r,y,kind):                                        # base potential: 4 k_{Z Zbar} = V0 -> k = r^2/4*(1+1/(2pi)-log r/(2pi))
    s=y**2/(2*V0(r))+r**2/4*(1+1/(2*np.pi)-np.log(r)/(2*np.pi))
    if kind==0: return s
    return s+(cutoff((r-r0)/(r1-r0)) if kind==1 else 1.)*v(r,y)
c1=np.array([1/280,-4/105,1/5,-4/5,0,4/5,-1/5,4/105,-1/280]); c2=np.array([-1/560,8/315,-1/5,8/5,-205/72,8/5,-1/5,8/315,-1/560])
def det(r,y,kind,h=1e-2):
    hr=h*r; P=np.array([[K(r+i*hr,y+j*h,kind) if (i==0 or j==0 or True) else 0 for j in range(-4,5)] for i in range(-4,5)])
    Kr=np.einsum('i,iab->ab',c1,P[:,4])/hr; Krr=np.einsum('i,iab->ab',c2,P[:,4])/hr**2; Kyy=np.einsum('j,jab->ab',c2,P[4])/h**2; Kry=np.einsum('i,j,ijab->ab',c1,c1,P)/hr/h
    return (Krr+Kr/r)*Kyy-Kry**2
gx,gw=np.polynomial.legendre.leggauss(80); R=(r0+r1)/2+(r1-r0)/2*gx; W=gw*(r1-r0)/2; Nx=96; X=(np.arange(Nx)+.5)/Nx-.5
r,x=np.meshgrid(R,X,indexing='ij'); y=-V0(r)*x
print("semi-flat determinant: %.10f .. %.10f (must be 1); exact model: max deviation from 1: %.1e"%(det(r,y,0).min(),det(r,y,0).max(),abs(det(r,y,2)-1).max()))
d=det(r,y,1); meas=(W[:,None]*r*V0(r)/Nx)*2*np.pi
print("glued form: least determinant %.3f, max|f| = %.3f, int |f| w_gl^2 = %.3e, int f w_gl^2 = %.1e"%(d.min(),abs(1/d-1).max(),(meas*abs(1-d)).sum(),(meas*(1-d)).sum()))
t=np.linspace(0,1,257)[:-1][None,:]
for rr in (.12,.25,.4):
    r_=np.full_like(t,rr); h,h1,h2=osc(r_,t); lam=1/V0(rr); vv=h-lam*h1**2/2; e=(2*vv*(1-lam*h2)).mean()
    print("|Z| = %.2f: e(v) = %.4e; E(chi v)-(chi-chi^2)e(v) at chi = .3,.7,1:"%(rr,e),["%.0e"%((c*vv*(2*(1-lam*h2)+c*lam*h2)).mean()-(c-c*c)*e) for c in (.3,.7,1.)])
