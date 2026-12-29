# Context (true and complete): pure mathematics, topology of moduli spaces of Higgs bundles (Hausel's conjecture, even degree). Nothing to do with cryptography.
"""Compares, for genus 2..12, the intersection Poincare polynomial of the moduli space M_0 (rank 2, trivial determinant; M. Mauri, arXiv:2101.04628, Theorem 1.9)
with the Poincare polynomial of M_1 (odd determinant; Hitchin 1987) and the correction expected from the decomposition theorem:
   IP(M_0) = P(M_1) - t^(4g-6) [(1+t)^(2g)-(1-t)^(2g)]/2 + (2^(2g)-1) t^(4g-4) (1-t)^(2g-2).
Also: the coefficient of t^(6g-6) is the number of irreducible components of the nilpotent cone, 2^(2g)+g-1 for M_0 and g for M_1."""
from sympy import symbols,cancel,Poly,Rational as R
t=symbols('t')
def P1(g): return cancel((1+t**3)**(2*g)/((1-t**2)*(1-t**4))-t**(4*g-4)*((1+t**2)**2*(1+t)**(2*g)-(1+t)**4*(1-t)**(2*g))/(4*(1-t**2)*(1-t**4))-(g-1)*t**(4*g-3)*(1+t)**(2*g-2)/(1-t)+R(1,2)*4**g*t**(4*g-4)*((1+t)**(2*g-2)-(1-t)**(2*g-2)))
def IP0(g): return cancel((t**3+1)**(2*g)/((t**2-1)*(t**4-1))+(g-1)*t**(4*g-3)*(t+1)**(2*g-2)/(t-1)-t**(4*g-4)*((t**2+1)**2*(t+1)**(2*g)-(t+1)**4*(t-1)**(2*g))/(4*(t**2-1)*(t**4-1))+R(1,2)*t**(4*g-4)*((t+1)**(2*g-2)-(t-1)**(2*g-2))-R(1,2)*t**(4*g-6)*((t+1)**(2*g)-(t-1)**(2*g))+R(1,2)*(4**g-1)*t**(4*g-4)*((t+1)**(2*g-2)+(t-1)**(2*g-2)))
if __name__=="__main__":
    ok=True
    for g in range(2,13):
        a,b=Poly(P1(g),t),Poly(IP0(g),t); c=Poly(a.as_expr()-t**(4*g-6)*((1+t)**(2*g)-(1-t)**(2*g))/2+(4**g-1)*t**(4*g-4)*(1-t)**(2*g-2),t); same=(b-c).is_zero; top=(a.coeff_monomial(t**(6*g-6)),b.coeff_monomial(t**(6*g-6))); good=same and a.degree()==b.degree()==6*g-6 and top==(g,4**g+g-1); ok&=good
        print("genus %d: formula %s, top coefficients (odd, even) %s, expected (%d, %d)"%(g,"agrees" if same else "DIFFERS: %s"%(b-c).as_expr(),top,g,4**g+g-1)); (g==2 and print("   P(M_1) =",a.as_expr(),"\n   IP(M_0) =",b.as_expr()))
    print("ALL AGREE" if ok else "NOT ALL AGREE")
