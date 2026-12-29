# Mathematics, differential geometry and partial differential equations: calibrated (associative) three-folds in flat seven-space that describe domain walls between vacua of a
# supersymmetric gauge theory (Witten, hep-th/9706109, section 4). Nothing here concerns cryptography, security or code-breaking.
"""Pointwise inequalities on K-invariant associative planes that project to the (x,h) plane with positive orientation (Lemma 4 of result.md).  e = Re Omega(K,X,H).
 (e0) e >= g_xx^2/(a+g_xx);  (e1) |V_x| <= C (sqrt e + e);  (e2) |d_h ln V - 1/a| <= C (sqrt e + e) if |V| >= |W|;  (e3) |zeta_x| <= C (sqrt e + e);  (e4) |zeta_h| <= C (|V|+|W|)(sqrt e + e).
 Criterion: over random planes AND after local maximisation the ratio stays bounded when |p| is scaled from 1e-2 to 1e4 (C may depend on a).  (e2) is also tried without |V|>=|W|: it should then be unbounded (control)."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
import numpy as np
from maxprin import F as PHI, cross
from scipy.optimize import minimize
def ratios(a,V,W,y):
    K=np.array([0,0,a,-V.imag,V.real,W.imag,-W.real]); k=K/np.linalg.norm(K); y=y-k*(k@y); y=y/np.linalg.norm(y); P=np.array([y,cross(k,y)]); M=P[:,:2]
    d=np.linalg.det(M)
    if abs(d)<1e-14: return None
    T=np.linalg.solve(M,P); T=T-np.outer(T[:,2]/a,K); Vx,Vh=T[0,3]+1j*T[0,4],T[1,3]+1j*T[1,4]; Wx,Wh=T[0,5]+1j*T[0,6],T[1,5]+1j*T[1,6]
    zx,zh=Vx*W+V*Wx,Vh*W+V*Wh; gxx=-zx.imag; ghh=(np.conj(V)*Vh-np.conj(W)*Wh).real
    if a+gxx<=0: return None
    e=gxx-a*(Vx*Wh-Vh*Wx).imag; s=np.sqrt(max(e,0))+max(e,0)+1e-300
    return e*(a+gxx)/(gxx**2+1e-300),abs(Vx)/s,abs(Vh/V-1/a)/s,abs(zx)/s,abs(zh)/((abs(V)+abs(W))*s)
def vac_dir(a,V,W): # the plane of the vacuum: y = d/dx
    return np.eye(7)[0]
rng=np.random.default_rng(3)
for a in (.3,1.,3.):
    for size in (1e-2,1.,1e2,1e4):
        for cond in ('|V|>=|W|','|V|<|W|'):
            best=np.zeros(4); mn=9.
            def draw():
                m=np.exp(-abs(rng.normal())*2); V=size*np.exp(2j*np.pi*rng.random()); W=size*m*np.exp(2j*np.pi*rng.random()); return (V,W) if cond=='|V|>=|W|' else (W,V)
            tops=[[] for _ in range(4)]
            for t in range(4000):
                V,W=draw(); y=vac_dir(a,V,W)+rng.normal(size=7)*10**(rng.uniform(-4,2)); r=ratios(a,V,W,y)
                if r is None: continue
                mn=min(mn,r[0])
                for i in range(4): tops[i].append((r[i+1],V,W,y))
            for i in range(4):
                tops[i].sort(key=lambda q:-q[0])
                for q in tops[i][:3]:
                    V,W=q[1],q[2]
                    f=lambda y: -(ratios(a,V,W,y) or (0,)*5)[i+1]
                    o=minimize(f,q[3],method='Nelder-Mead',options=dict(maxiter=600)); best[i]=max(best[i],-o.fun)
            print('a %.1f |p| %.0e %s  min (e0) ratio %.4f   max (e1) %.3g (e2) %.3g (e3) %.3g (e4) %.3g'%(a,size,cond,mn,*best),flush=True)
