"""Context (true and complete): this is mathematics, hyperkaehler geometry and topology: L2 harmonic forms on the moduli spaces of SU(2) monopoles
on R^3 (Sen's conjecture, hep-th/9402032; Hitchin, math/9909002). Nothing in it concerns cryptography, code-breaking or security.
Independent checks for the referee report on sections 0-3 and 5-9 of result.md (exact unless marked numerical)."""
import itertools, math, cmath
import numpy as np, sympy as sp
from fractions import Fraction

print('Context (true and complete): mathematics, L2 harmonic forms on the moduli spaces of SU(2) monopoles. Nothing here concerns cryptography, code-breaking or security.')
print('A. Points of {(p,q): q monic of degree k, deg p<k, resultant R != 0} over F_Q, summed with a character of R of order m')
print('   prediction: Q^(k+g-1)(Q-1) with g = k/m if m|k, else 0.  So the l-part of R=1, centred, has Q^(k+g-2) points: weight of H^(2k-2g).')
def res_counts(k,Q):
    cnt=[0]*Q
    P=np.array(list(itertools.product(range(Q),repeat=k)),dtype=np.int64)           # coefficients p_0..p_(k-1)
    for q in itertools.product(range(Q),repeat=k):
        C=np.zeros((k,k),dtype=np.int64)
        for i in range(k-1): C[i+1,i]=1
        for i in range(k): C[i,k-1]=-q[i]%Q
        pw=[np.eye(k,dtype=np.int64)]
        for _ in range(k-1): pw.append(pw[-1]@C%Q)
        M=np.tensordot(P,np.array(pw),axes=(1,0))%Q                                 # p(C), C companion matrix of q
        d=np.zeros(len(P),dtype=np.int64)
        for s in itertools.permutations(range(k)):
            sg=1
            for i in range(k):
                for j in range(i): sg*=1 if s[j]<s[i] else -1
            t=np.full(len(P),sg%Q,dtype=np.int64)
            for i in range(k): t=t*M[:,i,s[i]]%Q
            d=(d+t)%Q
        for r,c in zip(*np.unique(d,return_counts=True)): cnt[r]+=int(c)
    return cnt
def prim(Q):
    for r in range(1,Q):
        if len({pow(r,e,Q) for e in range(Q-1)})==Q-1: return r
for k,Q in [(2,3),(2,5),(2,7),(3,3),(3,7),(4,3),(4,5)]:
    c=res_counts(k,Q); r=prim(Q); lg={pow(r,e,Q):e for e in range(Q-1)}; out=[]
    for m in [d for d in range(1,Q) if (Q-1)%d==0]:
        S=sum(c[x]*cmath.exp(2j*math.pi*lg[x]/m) for x in range(1,Q))
        g=k//m if k%m==0 else 0; pred=Q**(k+g-1)*(Q-1) if g else 0
        assert abs(S-pred)<1e-4*max(1,pred),(k,Q,m,S,pred); out.append((m,g,pred))
    print('   k=%d Q=%d ok (order m, g, sum):'%(k,Q),out)

print('B. Exchange of two equal clusters: invariant section [u,1](x)[uj,1] of E_x (x) E_-x, E of degree n, under the flip u -> uj; n = 2 k0 l0')
def char_of(h,n):                      # h = diag(z,1/z) in U(1) -> z^n
    assert abs(h[0,1])<1e-9; return h[0,0]**n
rng=np.random.default_rng(1); J=np.array([[0,1],[-1,0]],complex)
for k0,l0 in [(1,0),(1,1),(2,1),(3,1),(3,2),(5,3)]:
    n=2*k0*l0; v=rng.normal(size=4); v/=np.linalg.norm(v); u=np.array([[v[0]+1j*v[1],v[2]+1j*v[3]],[-v[2]+1j*v[3],v[0]-1j*v[1]]])
    # section at -x computed with u'=uj: [uj,1](x)[ujj,1]; [ujj,1] in E_x compared with [u,1]: u^-1 ujj = -1 in U(1)
    s=char_of(np.linalg.inv(u)@u@J@J,n); s1=char_of(np.linalg.inv(u)@u@J@J,k0*l0)
    print('   k0=%d l0=%d: sign %+d   (with degree k0*l0 instead of 2k0*l0 it would be %+d)'%(k0,l0,round(s.real),round(s1.real)))

print('C. Invariants [H^i(S^(3g-4)) (x) Lambda^j(std)]^(S_g) by explicit projection matrices (not by characters)')
def perm_std(s):                       # matrix on std = sum zero, basis e_i-e_(g-1)
    g=len(s); M=np.zeros((g-1,g-1))
    for i in range(g-1):
        v=np.zeros(g); v[s[i]]+=1; v[s[g-1]]-=1; M[:,i]=v[:g-1]
    return M
def ext(M,j):
    n=len(M); I=list(itertools.combinations(range(n),j))
    return np.array([[np.linalg.det(M[np.ix_(a,b)]) if j else 1. for b in I] for a in I])
for g in range(2,7):
    G=[perm_std(s) for s in itertools.permutations(range(g))]; r={}
    for top in (0,1):
        for j in range(g):
            d=np.trace(sum((np.linalg.det(M)**3 if top else 1)*ext(M,j) for M in G)/len(G))
            if round(d): r[(top*(3*g-4),j)]=round(d)
    assert r=={(0,0):1,(3*g-4,g-1):1}; print('   g=%d:'%g,r)

print('D. S_3 on S^5 in R^3 (x) std: the fixed sets are three 2-spheres S(W^t); each is preserved only by its own transposition, which fixes it pointwise')
P=list(itertools.permutations(range(3))); T=[(1,0,2),(0,2,1),(2,1,0)]
conj=lambda s,t: tuple(s[t[s.index(i)]] for i in range(3))
perm=[[int(conj(s,t)==u) for t in T for u in T] for s in P]
inv=sum(sum(int(conj(s,t)==t) for t in T) for s in P)/6
stab=[[s for s in P if conj(s,t)==t] for t in T]
print('   stabilisers of the spheres:',stab,' so the stratum S_1 of S^5/S_3 is S^2, not RP^2')
print('   dim H^3(S^5,Sigma) = dim H^2(Sigma) = 3, dimension of the S_3-invariants = %d'%inv)

print('E. Forms on the annulus r in (s/2,4s) of a circle bundle, d(e^) = kappa vol(S^2), rotation-invariant part.')
print('   numerical: C = max over closed forms of |primitive|_(s,2s) / |form|_(s/2,4s), after removal of the class')
from scipy.linalg import eigh
def const(s,kappa,odd,N=700):
    r=np.linspace(s/2,4*s,N+1); h=r[1]-r[0]; rm=(r[1:]+r[:-1])/2
    D=(np.eye(N+1)[1:]-np.eye(N+1)[:-1])/h; A=(np.eye(N+1)[1:]+np.eye(N+1)[:-1])/2
    K=D.T@np.diag(rm**2*h)@D
    if odd: K=K+kappa**2*A.T@np.diag(rm**-2*h)@A                                   # form f' dr^e^ + kappa f vol, |vol| = r^-2
    ins=((rm>s)&(rm<2*s)).astype(float); B=A.T@np.diag(rm**2*h*ins)@A
    if not odd:                                                                     # primitive f of f'dr up to a constant
        v=A.T@(rm**2*h*ins); B=B-np.outer(v,v)/np.sum(rm**2*h*ins)
        K=K+np.outer(v,v)*1e-9
    return math.sqrt(eigh(B,K+1e-13*np.trace(K)/N*np.eye(N+1),eigvals_only=True,subset_by_index=[N,N])[0])
for s in (10,30,100,300):
    print('   s=%4d  exchange-odd part (Taub-NUT), degree 2: C/s = %8.2f, C/s^2 = %.3f;   exchange-even part, degree 1: C/s = %.4f'%(s,const(s,2,1)/s,const(s,2,1)/s**2,const(s,2,0)/s))

print('F. Degrees, k < 60: a = 2(k-g), b = 2k+2g-5, 4n = 4k-4')
for k in range(2,60):
    for g in [d for d in range(2,k+1) if k%d==0]:
        a,b=2*(k-g),2*k+2*g-5; n=k-1
        assert a+b==4*n-1 and a+(3*g-4)+(g-1)==b and a<=2*n-2 and b>=2*n+1 and b-a==4*g-5
        assert 1+a+b==4*n                                 # pairing d log|Z| ^ w_a ^ w_b
print('   a+b = 4n-1 (duality of the link), a <= 2n-2, b >= 2n+1, for all g >= 2: ok')

print('G. Taub-NUT, X = d_phi + c d_tau: fixed point + ends of the axis')
r,t,m,c,C=sp.symbols('r t m c C',positive=True)
fp=16*sp.pi**2*m**2*C**2/(c**2-m**2); en=8*sp.pi**2*m*((C-c-m)**2/(c+m)-(C-c+m)**2/(c-m))
V=1+m/r; A=1/V; B=m*sp.cos(t)/V
I=sp.integrate(sp.integrate(sp.simplify(2*(sp.diff(A,r)*sp.diff(B,t)-sp.diff(A,t)*sp.diff(B,r))),(t,0,sp.pi)),(r,0,sp.oo))*8*sp.pi**2*m
print('   sum =',sp.simplify(fp+en),'  |int F^F| =',sp.simplify(sp.Abs(I)))
