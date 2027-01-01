# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable (L2) harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.
"""Test of Proposition p:near and of (e:subh), (e:xpm) of part1-q.tex (a test, no part of the proof).

Solutions of Hitchin's equations on C with -det f = zeta^2, f(0) != 0.  Holomorphic frame with
f = [[zeta,1],[0,-zeta]], |e_1|^2 = e^p, e_2 = k e_1 + e^{-p/2} (unit vector orthogonal to e_1), k = conj(zeta) q(r):
  dd-bar p = e^{2p} ( |dbar k|^2 + |1-2 zeta k|^2 ),   d( e^{2p} dbar k ) = -2 conj(zeta) e^{2p} (1-2 zeta k).
Then |f(0)| = e^{p(0)}, x^+ = lim r p'(r)/2.  Expected: x^+ = |f(0)|^2/2 + O(|f(0)|^3) for small f(0),
0 < x^+ < 1, and x^+ + x^- = 1, where x^- belongs to the other eigenline (computed from |e_-|^2, e_- = e_1 - 2 zeta e_2).
"""
import numpy as np
from scipy.integrate import solve_bvp
R=3.5; eps=1e-3
def rhs(r,Y):
    p,dp,q,s=Y                       # s = dbar k = q + r q'/2
    dq=2*(s-q)/r
    B=1-2*r*r*q
    ddp=4*np.exp(2*p)*(s*s+B*B)-dp/r
    # d s = (conj(zeta)/2r) s' ;  d p = (conj(zeta)/2r) p'  ->  s'/(2r) + (p'/r) s = -2 B
    ds=-4*r*B-2*dp*s
    return np.vstack([dp,ddp,dq,ds])
def solve(p0,guess):
    bc=lambda a,b:np.array([a[0]-p0,a[1]-eps*2*np.exp(2*p0)*(a[3]**2+1),a[2]-a[3],b[2]-1/(2*R*R)])
    return solve_bvp(rhs,bc,guess[0],guess[1],tol=1e-8,max_nodes=100000)
r=np.concatenate([np.linspace(eps,R,2000)])
g=-np.expm1(-2*r*r)/(2*r*r); sb=np.exp(-2*r*r)
p0=-3.0
Y=np.vstack([p0+0*r,0*r,g,sb]); sol=None
print("  |f(0)|      x+        |f0|^2/2   (x+-|f0|^2/2)/|f0|^3    x-        x+ + x-")
for p0 in [-3,-2.5,-2,-1.5,-1,-0.8,-0.6]:   # for larger p0 the solver did not converge with this mesh
    sol=solve(p0,(r,Y)); 
    if sol.status: print("no solution",p0,sol.message); break
    r,Y=sol.x,sol.y
    p,dp,q,s=Y; f0=np.exp(p0); xp=r[-1]*dp[-1]/2
    # |e_1-2 zeta e_2|^2 = |1-2 r^2 q|^2 e^p + 4 r^2 e^{-p}
    i=np.searchsorted(r,3.0); 
    L=np.log((1-2*r*r*q)**2*np.exp(p)+4*r*r*np.exp(-p))
    xm=r[i]*np.gradient(L,r)[i]/2
    print(f"{f0:9.5f} {xp:11.7f} {f0*f0/2:11.7f} {(xp-f0*f0/2)/f0**3:14.6f} {xm:14.7f} {xp+xm:11.7f}")
