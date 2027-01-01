"""Context (true and complete): this is mathematics, hyperkaehler geometry: L2 harmonic forms on the moduli spaces of SU(2) monopoles
(Sen's conjecture, hep-th/9402032). Nothing in it concerns cryptography, code-breaking or security.
Dimension of [ H^i(S^(3g-4)) (x) Lambda^j(std) (x) eps ]^(S_g) by characters, eps = 1 (true sign) and eps = sgn (wrong sign, as a control);
total degrees 2(k-g)+i+j against the two degrees 2k-2 and 2k-3 in which Theorem B needs zero."""
from sympy.utilities.iterables import partitions
from fractions import Fraction
from math import factorial
def mult(g,i,j,eps):
    tot=Fraction(0)
    for p in partitions(g):
        z=1
        for r,m in p.items(): z*=r**m*factorial(m)
        sgn=(-1)**sum((r-1)*m for r,m in p.items())
        # det(1+t P) on C^g = prod (1-(-t)^r)^m ; divide by (1+t) for std
        pol=[1]
        for r,m in p.items():
            for _ in range(m):
                q=[0]*(len(pol)+r)
                for a,x in enumerate(pol): q[a]+=x; q[a+r]-=x*(-1)**r
                pol=q
        quo=[]; rem=0
        for a in range(g): rem=pol[a]-rem; quo.append(rem)
        chi=quo[j] if j<=g-1 else 0
        h=1 if i==0 else sgn**3          # H^top of the sphere: determinant of S_g on R^3 (x) std
        tot+=Fraction(h*chi*(sgn if eps else 1),z)
    assert tot.denominator==1
    return int(tot)
for eps in(0,1):
    print('sign character' if eps else 'trivial character (the true one)')
    for g in range(2,9):
        deg=sorted(i+j for i in(0,3*g-4) for j in range(g) for _ in range(mult(g,i,j,eps)))
        need={2*g-2,2*g-3}
        print('  g=%d  degrees minus 2(k-g): %s   needed empty: %s   ok: %s'%(g,deg,sorted(need),not need&set(deg)))
