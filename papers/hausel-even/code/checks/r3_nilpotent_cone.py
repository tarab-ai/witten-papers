# Context (true and complete): pure mathematics, topology of moduli spaces of Higgs bundles (Hausel's conjecture, even degree). Nothing to do with cryptography.
r"""Referee's check of analysis-3.md, Sections 1, 2, 5 at the point q = 0, from first principles (Mauri's Theorem 1.9 is used only for the comparison at the end).
IH(M_0) = H(h^{-1}(0); IC) is pure, so its Poincare polynomial is the E-polynomial with coefficients in IC, at u = v = -t, L = uv = t^2, of the nilpotent cone. This is summed over the strata
  N^s  stable bundles, phi = 0  (mass of all bundles minus the unstable and the strictly semistable ones);
  C_d  nilpotent phi != 0, kernel of degree -d, 1 <= d <= g-1  (affine bundle over the pairs (K',D), K'^2 K = O(D));
  S_1 over 0 = (Jac \ J[2])/+-  with the stalk 1 + L + ... + L^(2g-4) of IC, on which the exchange L <-> L^(-1) acts by (-1)^j in degree 2j;
  S_0: 4^g points, with the stalk s_0(L) of IC of the cone W = H^g (x) su(2) /// SU(2), which is computed here from the number of points of W
       and L^(6g-6) s_0(1/L) - s_0(L) = E(W - 0; IC)  (Poincare duality on the cone, degree s_0 < 3g-3 in L).
Then v := dim of a summand of Rh_* IC at 0 is read off from IP(M_0) = P(M_1) - S_O + S_L-terms + v t^(6g-6).
The same method gives P(M_1) for odd degree, against Hitchin's formula: a test of the method."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../../../../lib')); sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '..'))
from sympy import symbols,cancel,Poly,Rational as R,binomial,expand
from topology_check import P1,IP0
from wlab import cases
t,x=symbols('t x'); L=t**2
def pol(e): return Poly(cancel(e),t)
def coef(e,x,m): return Poly(expand(e),x).coeff_monomial(x**m)
def run(g):
    J=(1+t)**(2*g); Jm=(1-t)**(2*g); four=4**g                                   # points of Jac; of its twist by L -> L^(-1)
    zeta2=(1+t/L**2)**(2*g)/((1-L**-2)*(1-L**-1))                                # zeta function of C at 2 (eigenvalues -t of Frobenius on H^1)
    # ---- the cone W
    q=symbols('q')
    tot=cancel((q**(6*g)+(q**3-1)*q**(4*g))/q**3)
    irr=tot-1-(q+1)*(q**(2*g)-1)-q**2*(q**(2*g)-1)-(q+1)*(q**(2*g)-1)*(q**(2*g-1)-q)
    Ws=Poly(cancel(irr/(q**3-q)),q)                                              # polynomial: the action of PGL_2 is free
    rhs=Ws+Poly((q**(2*g)-1)*sum(q**j for j in range(0,2*g-3,2)),q)              # stratum (C^(2g) - 0)/+-: only the invariant classes contribute
    top=6*g-6; s0=sum(rhs.coeff_monomial(q**(top-j))*q**j for j in range(0,3*g-3))
    ok_kl=(rhs-Poly(cancel(q**top*s0.subs(q,1/q))-s0,q)).is_zero
    s0L=s0.subs(q,L)
    # ---- even degree
    mass=L**(3*g-3)*zeta2/(L-1)
    uns=sum(J*L**(-(2*d+1-g)) for d in range(1,2))/(L-1)**2                      # d = 1, 2, ...: geometric series in L^(-2)
    uns=uns/(1-L**-2)
    ss1=(J-four)/2*(1/(L-1)**2+2*(L**(g-1)-1)/(L-1)**2)+(Jm-four)/2/(L**2-1)
    ss2=four*(1/((L**2-1)*(L**2-L))+(L**g-1)/(L*(L-1)**2))
    Ns=pol((mass-uns-ss1-ss2)*(L-1))
    def pairs(m):                                                               # number of (K',D), K'^2 K = O(D), deg D = m > 0: covers of Sym^m C
        triv=coef((1+x*t)**(2*g)*sum(x**i for i in range(m+1))*sum((L*x)**i for i in range(m+1)),x,m)
        return triv+(four-1)*binomial(2*g-2,m)*t**m
    Cd=[pairs(2*g-2-2*d)*L**(2*d+g-1) if d<g-1 else four*L**(3*g-3) for d in range(1,g)]
    S1=sum(L**j*((J+(-1)**j*Jm)/2-(four if j%2==0 else 0)) for j in range(0,2*g-3))
    IP=pol(Ns.as_expr()+sum(Cd)+S1+four*s0L)
    # ---- odd degree
    masso=L**(3*g-3)*zeta2/(L-1); unso=J*L**(-(1+1-g))/(L-1)**2/(1-L**-2)         # sub of degree l >= 1, quotient 1-l: chi = 2l-1+1-g
    No=pol((masso-unso)*(L-1))
    Co=[]
    for l in range(0,-(g-1),-1):                                                # kernel of degree l, 2-g <= l <= 0, deg D = 2l-1+2g-2 > 0, h^1 of degree 2l-1
        m=2*l-1+2*g-2; Co.append(pairs(m)*L**(1-2*l+g-1))
    P=pol(No.as_expr()+sum(Co))
    p1=pol(P1(g)); m0=pol(IP0(g))
    SO=((1+t)**(2*g)-(1-t)**(2*g))/2*t**(4*g-6); SL=(four-1)*t**(4*g-4)*(1-t)**(2*g-2)
    rest=pol(IP.as_expr()-P.as_expr()+SO-SL); mon=t**(6*g-6)
    v=rest.coeff_monomial(mon); only=(rest-Poly(v*mon,t)).is_zero
    print("genus %d: stalk of IC of W at 0: %s, duality %s, largest degree 2*%d <= 6g-7 = %d: %s"%(g,Poly(s0,q).as_expr(),ok_kl,Poly(s0,q).degree(),6*g-7,2*Poly(s0,q).degree()<=6*g-7))
    print("   odd degree: nilpotent cone gives Hitchin's P(M_1): %s;  even degree: IP(M_0) from the strata = Mauri's formula: %s"%((P-p1).is_zero,(IP-m0).is_zero))
    print("   IP(M_0) - P(M_1) + S_O - S_L = v t^(6g-6) with v = %s, no other term: %s;  components (coefficient of t^(6g-6)): even %s = 4^g+g-1: %s, odd %s = g: %s"%(v,only,IP.coeff_monomial(mon),IP.coeff_monomial(mon)==four+g-1,P.coeff_monomial(mon),P.coeff_monomial(mon)==g))
    if g<=3: print("   IP(M_0) =",IP.as_expr())
    return ok_kl and (P-p1).is_zero and (IP-m0).is_zero and v==0 and only
if __name__=="__main__":
    r=cases.run(run,[(g,) for g in range(2,11)])
    print("ALL RIGHT, genus 2 to 10" if all(r) else "SOMETHING DIFFERS")
