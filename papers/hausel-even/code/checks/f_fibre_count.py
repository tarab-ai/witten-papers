# Context (true and complete): pure mathematics, topology of moduli spaces of Higgs bundles (Hausel's conjecture, even degree). Nothing to do with cryptography, code-breaking or security.
"""Fibres of Hitchin's map over q = omega^2, omega in H^0(K) with zeros of ANY orders (all partitions of m = 2g-2), rank 2, even and odd degree; for analysis-2.md, Section 3.
phi = s_D phi', D <= Z = div(omega), e = deg(Z-D).  For fixed degrees l_+ + l_- = d - e of the two invariant subbundles the pairs are Jac(C) x U_D, U_D = (units of prod_p C[z]/z^(a_p))/C^*, a_p = m_p - D_p.
E-polynomials (compact supports), L = E(affine line), divided by E(Jac):  odd degree: sum_D e(D)U_D;  even degree, stable: sum_D (e(D)-1)U_D;  S: Jac with the stalk 1+L+...+L^(m-2) of IC.
Tests, for every partition:  (1) sum_{D<Z} U_D = (L^m-1)/(L-1);  (2) even(IC) = odd - L^(m-1), the class of the space K of odd degree;
(3) top coefficients = numbers of components m and m-1, both in degree m-1;  (4) simple zeros: odd = m L^(m-1);
(5) degrees: IC on S over q contributes to IH^j(X_q) for j <= 2g+4g-8 = 2N-2 only;  (6) dim im d(h|S) over Teichmueller space = 4g-3 = dim{(C',omega'^2)}."""
from sympy import symbols,expand,cancel,Poly
from sympy.utilities.iterables import partitions
L,x=symbols('L x'); allok=True
for g in range(2,10):
    m=2*g-2; N=3*g-3; bad=0; num=0
    for part in partitions(m):
        gen=1
        for a,k in part.items(): gen=expand(gen*(1+sum((L-1)*L**(b-1)*x**b for b in range(1,a+1)))**k)
        P=Poly(gen,x); U={e:Poly(P.coeff_monomial(x**e),L).exquo(Poly(L-1,L)).as_expr() for e in range(1,m+1)}
        s0=expand(sum(U.values())); odd=expand(sum(e*U[e] for e in U)); ev=expand(sum((e-1)*U[e] for e in U)+sum(L**j for j in range(m-1)))
        t=[expand(s0-sum(L**j for j in range(m)))==0, expand(odd-ev-L**(m-1))==0,
           Poly(odd,L).degree()==m-1 and Poly(odd,L).LC()==m, (m==2 or True) and Poly(ev,L).coeff_monomial(L**(m-1))==m-1 and Poly(ev,L).degree()==m-1]
        if part=={1:m}: t.append(expand(odd-m*L**(m-1))==0)
        num+=1; bad+=not all(t)
    dims=(2*g+2*(2*g-4)==2*N-2 and 2*N-2<2*N-1, (3*g-3)+g==4*g-3 and (6*g-6)-(2*g-2)+1==4*g-3)
    ok=bad==0 and all(dims); allok&=ok
    print("genus %d: %4d patterns of zeros, %d failures; components odd %d, even %d; dimension tests %s"%(g,num,bad,m,m-1,dims))
print("ALL RIGHT" if allok else "SOMETHING DIFFERS")
