# Context (true and complete): pure mathematics, topology of moduli spaces of Higgs bundles (Hausel's conjecture, even degree). Nothing to do with cryptography.
"""The identity of topology_check.py for EVERY genus: (1+t)^(2g), (1-t)^(2g), (1+t^3)^(2g), t^(4g), 4^g and g are replaced by independent variables A,B,D,T,C,g.
IP(M_0) (Mauri, arXiv:2101.04628, Theorem 1.9) - P(M_1) (Hitchin) = (4^g-1) t^(4g-4)(1-t)^(2g-2) - t^(4g-6)[(1+t)^(2g)-(1-t)^(2g)]/2 (even powers: (t-1)^(2g)=(1-t)^(2g)).
Second part: the number of components of the nilpotent cone counted from the dimensions, genus 2..40, and the bound for the punctual summand V_0."""
from sympy import symbols,together,simplify,Rational as R
t,A,B,D,T,C,g=symbols('t A B D T C g')
a,b=A/(1+t)**2,B/(1-t)**2                       # (1+t)^(2g-2), (1-t)^(2g-2)
P1=D/((1-t**2)*(1-t**4))-T*t**-4*((1+t**2)**2*A-(1+t)**4*B)/(4*(1-t**2)*(1-t**4))-(g-1)*T*t**-3*a/(1-t)+R(1,2)*C*T*t**-4*(a-b)
P0=D/((t**2-1)*(t**4-1))+(g-1)*T*t**-3*a/(t-1)-T*t**-4*((t**2+1)**2*A-(t+1)**4*B)/(4*(t**2-1)*(t**4-1))+R(1,2)*T*t**-4*(a-b)-R(1,2)*T*t**-6*(A-B)+R(1,2)*(C-1)*T*t**-4*(a+b)
print("identity for every genus:",simplify(together(P0-P1-(C-1)*T*t**-4*b+T*t**-6*(A-B)/2))==0)
ok=True
for G in range(2,41):
    odd=1+sum(1 for d in range(0,G) if 2*G-3-2*d>=0)                                   # zero section; kernel of degree -d, divisors of degree 2G-3-2d > 0: connected
    even=1+sum((1 if 2*G-2-2*d>0 else 4**G) for d in range(1,G))                        # divisors of degree 2G-2-2d; for degree 0 the 4^G roots L^2=K^(-1)
    ok&=(odd==G and even==4**G+G-1 and even-G-(4**G-1)==0)
print("components: odd = g, even = 4^g+g-1, bound for dim V_0 = 0, genus 2..40:",ok)
