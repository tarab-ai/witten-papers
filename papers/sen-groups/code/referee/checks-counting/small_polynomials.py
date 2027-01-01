# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of magnetic
# monopoles on R^3 (generalised Sen conjecture). It has nothing to do with cryptography, code-breaking or security.
# REFEREE CHECK of (6.3) and Lemma 6.6: P(x)=sum n_q x^q, computed by averaging characters over the symmetric groups (not by the closed
# formula of the paper), with dim H(m,lam) from Theorem 1.1.  Tests: P(-1) = 1 or 0 as in Lemma 6.7; coefficient of the top degree
# 4|m|-4 is 1 for lam=0 (so M_m is connected, granted Prop. 6.4: the number of components is dim H_c^{4|m|-4} <= n_{4|m|-4}).
from fractions import Fraction as Fr
from math import gcd, factorial
from functools import reduce, lru_cache
from collections import Counter
import itertools, sympy as sp
x=sp.symbols('x')
G={'A2':(((1,0),1),((0,1),1),((1,1),1)),'A3':tuple((c,1) for c in ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,1,1))),
   'B2':(((1,0),1),((0,1),2),((1,1),1),((2,1),2)),'G2':(((1,0),1),((0,1),3),((1,1),1),((2,1),1),((3,1),3),((3,2),3))}
NU={'A2':(1,1),'A3':(1,1,1),'B2':(1,2),'G2':(1,3)}
def h(g,m,lam):
    k=reduce(gcd,m); p=tuple(a//k for a in m)
    for c,nu in G[g]:
        if c==p:
            l=lam*k*nu
            return int(l.denominator==1 and gcd(k,int(l))==1)
    return 0
def parts(n,mx=None):
    mx=mx or n
    if n==0: yield (); return
    for a in range(min(n,mx),0,-1):
        for r in parts(n-a,a): yield (a,)+r
@lru_cache(None)
def inv(n):      # (1/n!) sum_sigma sgn(sigma)^3 det(1+x sigma | C^n)
    s=0
    for p in parts(n):
        c=Counter(p); z=1
        for a,e in c.items(): z*=a**e*factorial(e)
        s+=sp.Rational(1,z)*(-1)**(n-len(p))*sp.prod([1-(-x)**a for a in p])
    return sp.expand(s)
def P(g,m,lam):
    r=len(m); sub=[c for c in itertools.product(*[range(a+1) for a in m]) if any(c) and h(g,c,lam)]
    tot=0
    def rec(i,left,N,term):
        nonlocal tot
        if not any(left):
            tot+=x**(3*(N-1))*sp.cancel(term/(1+x)) if N else 0; return
        if i==len(sub): return
        c=sub[i]; n=0
        while all(left[j]>=n*c[j] for j in range(r)):
            rec(i+1,tuple(left[j]-n*c[j] for j in range(r)),N+n,sp.expand(term*(inv(n) if n else 1)*x**(n*(2*sum(c)-2)))); n+=1
    rec(0,m,0,sp.Integer(1)); return sp.expand(tot)
for g,H in (('A2',6),('A3',5),('B2',6),('G2',6)):
    bad=0; cnt=0
    for m in itertools.product(range(H+1),repeat=len(NU[g])):
        if not 0<sum(m)<=H: continue
        N=reduce(gcd,[a*b for a,b in zip(m,NU[g])])
        for j in range(N):
            lam=Fr(j,N); p=P(g,m,lam); cnt+=1
            k=reduce(gcd,m); want=int(tuple(a//k for a in m) in [c for c,_ in G[g]])
            if p.subs(x,-1)!=want: bad+=1; print("MISMATCH",g,m,lam,p,want)
            if j==0 and sp.Poly(p,x).coeff_monomial(x**(4*sum(m)-4))!=1: bad+=1; print("TOP",g,m,p)
            if m in ((2,1),(2,2),(3,1)): print(f"  {g} m={m} lam={lam}: P = {p}")
    print(f"{g}: {cnt} pairs (m,lam) up to height {H}: failures {bad}",flush=True)
