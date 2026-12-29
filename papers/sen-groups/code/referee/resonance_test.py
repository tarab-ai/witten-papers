# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of
# magnetic monopoles on R^3 (generalised Sen conjecture). Nothing here concerns cryptography, code-breaking or security.
# REFEREE TEST (c): attempt at a counterexample to "small eigenvalues of A_s^2 = L2 harmonic forms + free states".
# Two copies of R^d joined by a neck: dr^2 + (1+r^2) dOmega^2, r in R, d = 2, 3, 4 (sphere S^{d-1}); forms invariant under SO(d).
# d = 2: dr/r and dtheta are zero-energy resonances (closed, coclosed, size 1/r, not L2, exponent b = 1 in Step 2).
# d >= 3: Step 2 gives b <= 0 or b >= d-1, r^{-b} is then L2 at infinity: no resonance.
# Naive prediction (Prop. 6.3): degree 1: 1 (r^{1-d} dr), degree d-1: 1 (its dual), degree d: 2 (two free ends) for d >= 3 [d=3: 1,1,2 in degrees 1,2,3];
# for d = 2 no L2 harmonic form, so 0 in degree 1 and 2 in degree 2, which contradicts chi_c = 0.
# "mass" = share of the norm of the lowest eigenforms at s^(1/4) < |r| < s^(3/4): Theorem 5.3 says it tends to 0.
import numpy as np, scipy.linalg as sl
def tau(t):
    u=np.clip(t-1,0,1); H=u**3-u**4/2+15*(u**3/3-u**4/2+u**5/5)
    return np.where(t<=1,1.0,np.where(t>=2,np.maximum(t,1.0),1+H))
def run(d,s,b,n=700,Rm=40.):
    x=np.linspace(-np.arcsinh(Rm*s),np.arcsinh(Rm*s),2*n+1); r=np.sinh(x); xm=.5*(x[1:]+x[:-1]); rm=np.sinh(xm); dr=np.diff(r)
    node=np.zeros(2*n+1); node[:-1]+=dr/2; node[1:]+=dr/2
    rho=lambda r:np.sqrt(1+r*r); out={}
    # two independent pairs: 1 -> dr ;  vol_S -> dr vol_S
    for name,q0,e in (("1",0,0),("vol_S",d-1,-(d-1))):
        No=rho(r)**(d-1+2*e)*tau(abs(r)/s)**(2*(b+q0))*node; Ni=rho(rm)**(d-1+2*e)*tau(abs(rm)/s)**(2*(b+q0+1))*dr
        i=np.arange(2*n); D=np.zeros((2*n,2*n+1)); D[i,i]=-1/dr; D[i,i+1]=1/dr
        D=s*np.sqrt(Ni)[:,None]*D/np.sqrt(No)[None,:]; D=D[:,1:-1]
        U,S,Vt=np.linalg.svd(D,full_matrices=True)
        for q,vec,pos in ((q0,Vt,r[1:-1]),(q0+1,U.T,rm)):
            val=np.zeros(len(vec)); val[:len(S)]=S**2
            m=(abs(pos)>s**.25)&(abs(pos)<s**.75); o=np.argsort(val)[:3]
            out.setdefault(q,[]).extend([(val[k],(vec[k][m]**2).sum()) for k in o])
    return {q:sorted(v)[:4] for q,v in sorted(out.items())}
for d in (2,3,4):
    print(f"\nd={d}   (eigenvalue / mass at intermediate scales)")
    for s in (1e2,1e4,1e6):
        ev=run(d,s,1.)
        print(f"  s={s:.0e}: "+" | ".join(f"deg {q}: "+" ".join(f"{a:.4f}/{m:.3f}" for a,m in v[:3]) for q,v in ev.items()))
