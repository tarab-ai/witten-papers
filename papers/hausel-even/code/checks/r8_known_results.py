# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: square-integrable harmonic forms on moduli spaces of Higgs bundles (Hausel's conjecture, arXiv math/9805071), rank 2, even degree. It has nothing to do with cryptography, code-breaking or security.
r"""Reader B of the paper note-hausel-even: tests of Section 5 against published numbers which the paper does not use.
(1) Proposition p:T with the signs of its proof, split by the action of Gamma = Jac(C)[2]:
      P(M_1)  = E_0 + S_O + sum_{L != O} S_L ,   S_O = t^(4g-6) sum_{l odd} binom(2g,l) t^l ,  S_L  = t^(4g-4) sum_{l odd}  binom(2g-2,l) t^l
      IP(M)   = E_0       + sum_{L != O} S'_L ,                                                S'_L = t^(4g-4) sum_{l even} binom(2g-2,l) t^l
    E_0 (the Gamma-invariant part in even degree) is computed from Hitchin's P(M_1) and compared with Mauri (arXiv:2101.04628):
      a) Theorem 1.9 minus the S'_L;  b) Corollary 1.6: intersection Euler characteristic of the PGL_2 space 3*2^(2g-3), of the SL_2 space 2^(2g-2)(2^(2g-1)+1);
      b') for g = 2 the polynomial of the GL_2 space of Felisetti (arXiv:1805.05815, Theorem 1.2) = E_0 (1+t)^4, because the GL_2 space is (M x T^*Jac)/Gamma;
      c) his printed lists for g = 2,...,5;  d) top coefficient of E_0 = g (the number e in the proof of p:T), all coefficients of E_0 >= 0.
(2) Which p^*L', L' in Gamma, lie in the identity component of the kernel of the norm of the unramified double cover of L: exactly those which pair trivially with L.
    Model: H_1(C) with the basis a_1,b_1,...,a_g,b_g, L = the class with value 1 on a_1 and 0 on the others; H_1(C~) with the basis a~,b~,a_j',b_j',a_j'',b_j'' (j >= 2),
    p_*: a~ -> 2 a_1, b~ -> b_1, x', x'' -> x;  transfer: a_1 -> a~, b_1 -> 2 b~, x -> x'+x''.  Jac = H_1(R)/H_1(Z); identity component = image of the anti-invariant vectors."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '..'))
from itertools import product
from sympy import symbols,Poly,binomial
from topology_check import P1,IP0
t=symbols('t')
printed={2:[1,0,1,0,17,0,17],
 3:[1,0,1,6,2,6,17,6,81,12,396,6,66],
 4:[1,0,1,8,2,8,30,16,31,72,59,72,385,80,3955,80,3885,16,259],
 5:[1,0,1,10,2,10,47,20,48,140,93,150,304,270,349,522,1583,532,29414,532,72170,280,28784,30,1028]}
allok=True
for g in range(2,13):
    n=2*g-2
    SO=t**(4*g-6)*sum(binomial(2*g,l)*t**l for l in range(1,2*g+1,2))
    S1=t**(4*g-4)*sum(binomial(n,l)*t**l for l in range(1,n+1,2)); S0=t**(4*g-4)*sum(binomial(n,l)*t**l for l in range(0,n+1,2))
    E0=Poly(P1(g)-SO-(4**g-1)*S1,t); M=Poly(IP0(g),t)
    a=(M-E0-Poly((4**g-1)*S0,t)).is_zero
    b=E0.eval(-1)==3*2**(2*g-3) and M.eval(-1)==2**(2*g-2)*(2**(2*g-1)+1)
    c=M.all_coeffs()[::-1]==printed[g] if g in printed else None
    d=E0.coeff_monomial(t**(6*g-6))==g and all(x>=0 for x in E0.all_coeffs())
    ok=a and b and d and c is not False; allok&=ok
    print("genus %2d: Theorem 1.9 = E_0 + sum S'_L: %s;  Euler characteristics PGL_2 %d, SL_2 %d as in Corollary 1.6: %s;  printed list: %s;  top coefficient of E_0 = %d and E_0 >= 0: %s"%(g,a,E0.eval(-1),M.eval(-1),b,c,g,d))
    if g<=3: print("          E_0 =",E0.as_expr())
gl=(Poly(P1(2)-t**2*(4*t+4*t**3)-15*t**4*2*t,t)*Poly((1+t)**4,t)).all_coeffs()[::-1]==[1,4,7,8,9,12,15,16,14,8,2]
allok&=gl; print("genus  2: E_0 (1+t)^4 = Felisetti's polynomial for GL_2:",gl)
def components(g):
    m=2*(g-1)                                        # number of the classes a_j,b_j with j >= 2; vectors: (a~,b~,x',x'')
    def tr(v): return (v[0],2*v[1])+tuple(v[2:])+tuple(v[2:])
    def inv_part_twice(w): return (2*w[0],2*w[1])+tuple(w[2+i]+w[2+m+i] for i in range(m))*2      # w + sigma w
    # tr(v)/2 lies in V_- + Lambda  iff  tr(v) = w + sigma w for some integral w; coordinates of w + sigma w: (2Z, 2Z, any, the same)
    good=True
    for v in product((0,1),repeat=2*g):
        T=tr(v); inside=(T[0]%2==0 and T[1]%2==0)     # solvable iff the first two entries are even
        if inside:
            w=(T[0]//2,T[1]//2)+T[2:2+m]+(0,)*m; assert inv_part_twice(w)==T
        good&=(inside==(v[0]==0))                      # v[0] = value of L on v
    return good
for g in range(2,7):
    r=components(g); allok&=r
    print("genus %d: p^*L' in the identity component of ker Nm  iff  <L',L> = 0, all %d elements L': %s"%(g,4**g,r))
print("ALL RIGHT" if allok else "SOMETHING DIFFERS")
