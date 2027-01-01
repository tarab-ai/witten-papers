# Joyce's orbifold T^7/(Z_2)^3 (Compact 7-manifolds with holonomy G2, I), diagonal invariant metrics: best m of the family
import itertools, numpy as np
from math import pi
# generators: x_i -> s_i x_i + t_i
al=((-1,-1,-1,-1,1,1,1),(0,)*7); be=((-1,-1,1,1,-1,-1,1),(0,.5,0,0,0,0,0)); ga=((-1,1,-1,1,-1,1,-1),(.5,0,.5,0,0,0,0))
def comp(g,h): return (tuple(a*b for a,b in zip(g[0],h[0])), tuple((a*t+u)%1 for a,t,u in zip(g[0],h[1],g[1])))
e=((1,)*7,(0,)*7); G={e}
for g in(al,be,ga): G|={comp(g,h) for h in G}
print('order',len(G),' all metrics invariant: characters distinct ->',len({tuple(g[0][i] for g in G) for i in range(7)}))
phi=[(1,2,7,1),(1,3,6,1),(1,4,5,1),(2,3,5,1),(2,4,6,-1),(3,4,7,1),(5,6,7,1)]
print('phi monomials invariant:',all(np.prod([g[0][i-1] for i in m[:3]])==1 for g in G for m in phi))
# invariant functions exist on the orbit of k iff the projector on span{e(+-k)} is non-zero
modes=set()
for k in itertools.product(range(0,3),repeat=7):
    if not any(k): continue
    # orbit under sign changes; coefficient of e(k) in the average of e(k'.x) over G, k' in orbit of k
    orb={tuple(a*b for a,b in zip(g[0],k)) for g in G}
    ok=False
    for k0 in {tuple(s*x for s,x in zip(sg,k)) for sg in itertools.product((1,-1),repeat=7)}:
        d={}
        for s,t in G:
            kk=tuple(a*b for a,b in zip(s,k0)); d[kk]=d.get(kk,0)+np.exp(2j*pi*np.dot(k0,t))
        if max(abs(v) for v in d.values())>1e-9: ok=True;break
    if ok: modes.add(tuple(x*x for x in k))
Mo=np.array(sorted(modes)); mn=[r for r in Mo if not any((q<=r).all() and (q<r).any() for q in Mo)]
print('minimal modes (k_i^2):'); [print('  ',tuple(int(x) for x in r)) for r in mn]
# maximise V=prod(a_i)/8 with sum k_i^2 y_i >= 1, y_i=1/a_i^2: minimise sum log y_i (concave -> vertices)
from scipy.optimize import linprog
from itertools import combinations
A=np.array(mn,float); best=None
for c in combinations(range(len(A)),7):
    B=A[list(c)]
    if abs(np.linalg.det(B))<1e-9: continue
    y=np.linalg.solve(B,np.ones(7))
    if (y>1e-12).all() and (A@y>=1-1e-9).all():
        v=1/np.sqrt(np.prod(y))/8
        if best is None or v>best[0]: best=(v,y)
print('best: V=',best[0],' a_i^2=',1/best[1],' m=2 pi V^(1/7)=',2*pi*best[0]**(1/7),'  2pi*3^(-1/14)=',2*pi*3**(-1/14))
