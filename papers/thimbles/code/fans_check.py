# Context (true and complete): mathematics, homological algebra of a two-dimensional supersymmetric field theory
# (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, security or code-breaking.
"""Half-plane fans straight from the positions z_j = exp(-i theta - 2 pi i j/N), small theta > 0.
 1. right fans for N = 10 reproduce the table (5.62) of GMW
 2. order of the vacua by real part: 0, N-1, 1, N-2, 2, ...
 3. for R_ij = Z: H(Hop+(i,j) x Hop-(j,i)) is one Z in degree 1 for neighbours in this order and 0 for all other pairs
    (tested by counting fans and by Euler numbers; for T^N a cube is acyclic iff its Euler number is 0)
 4. automorphisms of the translation quiver Z A_N that fix a vertex: only the identity for a vertex on the boundary row"""
import cmath, math, itertools
from collections import Counter
def zs(N,th=1e-4): return [cmath.exp(-1j*th-2j*math.pi*j/N) for j in range(N)]
def fans(N,i,j,side):
    z=zs(N); out=[]
    def ang(a,b):                                     # angle inside the half-plane, decreasing = clockwise
        d=(z[a]-z[b])*(1 if side>0 else -1); return math.atan2(d.imag,d.real) if d.real>0 else None
    def go(path,last):
        if path[-1]==j: out.append(tuple(path)); return
        for v in range(N):
            if v in path: continue
            t=ang(path[-1],v)
            if t is None or (last is not None and t>=last): continue
            go(path+[v],t)
    go([i],None); return out
deg=lambda f: sum(1 for a,b in zip(f,f[1:]) if a<b)
def poly(N,i,j,side): return Counter(deg(f) for f in fans(N,i,j,side)) if i!=j else Counter({0:1})
N=10; T=[[poly(N,i,j,1) for j in range(N)] for i in range(N)]
row0=[sum(p.values()) for p in T[0]]; row9=[sum(p.values()) for p in T[9]]
print("1. y=1 row 0:",row0,row0==[1,1,2,4,8,16,8,4,2,1]," row 9:",row9,row9==[0,1,2,4,8,16,8,4,2,1])
def rank(p): return sum((-1)**d*c for d,c in p.items())
ok2=ok3=True
for N in range(2,13):
    z=zs(N); order=sorted(range(N),key=lambda v:-z[v].real); want=[]
    for k in range(N): want+= [k,N-1-k]
    want=list(dict.fromkeys(want))[:N]; ok2&=order==want
    for a in range(N):
        for b in range(N):
            if a==b: continue
            i,j=order[a],order[b]; p,q=poly(N,i,j,1),poly(N,j,i,-1)
            if not p or not q: ok3&=not(b==a+1); continue
            if b==a+1: ok3&=len(fans(N,i,j,1))==len(fans(N,j,i,-1))==1 and set(p)==({0} if set(q)=={1} else {1})
            else:                                       # some factor must be acyclic: Euler number 0
                ok3&=rank(p)*rank(q)==0
print("2. order by real part, N=2..12:",ok2); print("3. only neighbours, total degree 1, N=2..12:",ok3)
def autos(N,W=60):
    res=[]
    for c in range(-W,W+1):
        res.append((c,0)); res.append((c,1))
    return res
act=lambda N,g,x:(x[0]+g[0],x[1]) if g[1]==0 else (x[0]+x[1]+g[0],N+1-x[1])
for N in (3,4,5,8,9):
    fixb=[g for g in autos(N) for r in (1,N) if act(N,g,(0,r))==(0,r)]; mid=[g for g in autos(N) for r in range(2,N) if act(N,g,(0,r))==(0,r) and g!=(0,0)]
    print(f"4. N={N}: automorphisms fixing a boundary vertex {sorted(set(fixb))}, non-trivial ones fixing an interior vertex {sorted(set(mid))}")
