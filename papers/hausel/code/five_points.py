# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on Higgs bundle
# moduli spaces (sphere with n parabolic points). Nothing here concerns cryptography, code-breaking or security.
# 1. fixed components of the C^*-action (rank 2, strongly parabolic, degree 0, weights +-a_i): Betti numbers.
#    E=L+L', L=O(d), phi: L->L'K(D); J = set of points whose flag is L'. phi has m=-2d-2+|J| zeros, component P^m,
#    condition pardeg L = d + sum_{i not in J} a_i - sum_{i in J} a_i > 0, Morse index 2(N-m).
#    Component of stable bundles (phi=0): its Betti numbers follow from the wall-independent b_2=n+1 (checked below for n=4,5).
# 2. monodromy of the fibre lattice for n=5: s runs around z_i: T_i(v)=v+2<v,c_i>c_i, <c_i,c_j>=1 (i<j).
# 3. H^0,H^1,H^2 of P^1 with values in j_*Lambda^q; dimension of H^3(M-X_0) and rank of H_c^4 -> H^4.
# 4. algebra: |[F,F*]|^2=2(f^2-4|q|^2); d of an anti-self-dual form on a Gibbons-Hawking space.
import numpy as np, sympy as sp, itertools, random
from math import comb
random.seed(3)
def comps(n,a):
    N=n-3; out=[]
    for d in range(-n,n+1):
        for k in range(n+1):
            for J in itertools.combinations(range(n),k):
                m=-2*d-2+k
                if m<0: continue
                if d+sum(a[i] for i in range(n) if i not in J)-sum(a[i] for i in J)>0: out.append(m)
    return out
for n in (4,5):
    seen=set()
    for _ in range(300):
        a=[random.uniform(0,.5) for _ in range(n)]
        c=comps(n,a); N=n-3
        seen.add(tuple(sorted(c)))
    print(f"1. n={n}: numbers of zeros m of phi over all higher fixed components, by chamber:")
    tot=set()
    for c in sorted(seen,key=len):
        # contributions t^{2(N-m)}(1+t^2+..+t^{2m})
        b=[0]*(N+1)
        for m in c:
            assert m<=N
            for j in range(m+1): b[N-m+j]+=1
        tot.add((c.count(0),c.count(1),c.count(2),tuple(b)))
    for x in sorted(tot): print("   #m=0,1,2:",x[:3]," contribution to (b_0,b_2,..):",x[3])
C=sp.zeros(5,5)
for i in range(5):
    for j in range(5): C[i,j]=(j>i)-(j<i)
print("2. rank of the 5x5 intersection matrix:",C.rank())
ker=C.nullspace()[0]; print("   relation between the c_i:",list(ker))
# basis c_1..c_4, c_5 from the relation
G=C[:4,:4]; v5=sp.Matrix([-ker[i]/ker[4] for i in range(4)])
cyc=[sp.eye(4)[:,i] for i in range(4)]+[v5]
def Tm(c): return sp.eye(4)+2*c*(-(G*c)).T   # v -> v+2<v,c>c, <v,c>=v^T G c ; (Gc)^T v = c^T G^T v = -c^T G v
T=[]
for c in cyc:
    M=sp.zeros(4,4)
    for k in range(4):
        e=sp.eye(4)[:,k]; M[:,k]=e+2*(e.T*G*c)[0]*c
    assert (M.T*G*M-G)==sp.zeros(4,4); T.append(M)
P=sp.eye(4)
for M in T: P=P*M
Q=sp.eye(4)
for M in reversed(T): Q=Q*M
print("   det G =",G.det(),"; product of the five monodromies = +-1:",P==-sp.eye(4),P==sp.eye(4),Q==-sp.eye(4),Q==sp.eye(4))
def ext(M,q):
    I=list(itertools.combinations(range(4),q))
    return sp.Matrix(len(I),len(I),lambda r,c:M[list(I[r]),list(I[c])].det() if q else 1)
for q in (0,2,4):   # for q odd the product is -1: no local system on P^1, and H^*(B-0,R^q)=0 (five-points.md, 1.4)
    E=[ext(M,q) for M in T]; r=E[0].shape[0]
    h0=r-sp.Matrix.vstack(*[X-sp.eye(r) for X in E]).rank()
    h2=r-sp.Matrix.hstack(*[X-sp.eye(r) for X in E]).rank()
    inv=[r-(X-sp.eye(r)).rank() for X in E]
    chi=r*(2-5)+sum(inv)
    print(f"3. q={q}: rank {r}, invariants at the 5 points {inv}, h0={h0}, h2={h2}, h1={h0+h2-chi}")
    if q==2: h1=h0+h2-chi; hz=h0
k3=1+h1+5
print("   dim H^3(M-X_0) = 1 + h1(q=2) + 5 =",k3,"; b_2(M-X_0) = h0(q=2)+5 =",hz+5)
# chambers without stable bundles (b_0=1 already from the higher components) give all Betti numbers of M
full=[x[3] for x in sorted(tot) if x[3][0]==1]; assert set(full)=={(1,6,17)}
print("   Betti numbers b_0,b_2,b_4 of M (chambers without stable bundles):",full)
print("   rank of H_c^4 -> H^4 = 17 -",k3,"=",17-k3)
print("   comparison: core of the hyperpolygon space for 5 points, 1 + #{2-subsets} =",1+comb(5,2),"; for 4 points: 5-1 =",5-1)
rng=np.random.default_rng(0); w=0
for _ in range(500):
    F=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)); F-=np.trace(F)/2*np.eye(2)
    K=F@F.conj().T-F.conj().T@F; f=np.sum(abs(F)**2); q=-np.linalg.det(F)
    w=max(w,abs(np.sum(abs(K)**2)-2*(f*f-4*abs(q)**2)))
print("4. |[F,F*]|^2 = 2(f^2-4|q|^2): error",f"{w:.0e}")
x,y,z=sp.symbols('x y z'); X=(x,y,z)
V=sp.Function('V')(*X); t=[sp.Function('t%d'%i)(*X) for i in range(3)]
# w=tau^eta-V*tau, d eta=*dV. dw=(dtau)^eta - tau^*dV - d(V*tau): 3-form part without eta:
no_eta=-sum(t[i]*sp.diff(V,X[i]) for i in range(3))-sum(sp.diff(V*t[i],X[i]) for i in range(3))
print("   part of dw without eta = -V^{-1} div(V^2 tau):",sp.simplify(no_eta+sum(sp.diff(V**2*t[i],X[i]) for i in range(3))/V)==0)
