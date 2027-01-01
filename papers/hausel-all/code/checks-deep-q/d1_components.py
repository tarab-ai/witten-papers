# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on Hitchin's
# moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.
# deep-q.md, Section 1: components of the fibres over Q, their intersection numbers, and the class g.
# A. E-polynomial of X_b / (abelian factor), b = omega^2, div(omega) = sum k_j p_j, by strata: at p_j a rank 1 torsion-free module over
#    y^2 = z^{2k_j} is a free module over the partial normalization y^2 = z^{2k'_j}, 0 <= k'_j <= k_j.
#    Q_K: line bundles on two copies of C glued with orders k': sum k' stable bidegrees, units prod(C^* x C^{k'-1}) / C^*.
#    Q_L: two components (kernel of 1+sigma on Pic(C_L)), units prod(C^* x C^{k'-1}).
import itertools, sympy as sp
from fractions import Fraction as Fr
from math import comb
q=sp.symbols('q')
def EK(ks):
    s=0
    for kp in itertools.product(*[range(k+1) for k in ks]):
        m=sum(kp); pos=sum(1 for k in kp if k)
        if m: s+=m*(q-1)**(pos-1)*q**(m-pos)
    return sp.factor(sp.expand(s)),sp.Poly(sp.expand(s),q)
def EL(ks):
    s=2
    for k in ks: s*=1+sum((q-1)*q**(kp-1) for kp in range(1,k+1))
    return sp.Poly(sp.expand(s),q)
print("A. fibres over omega^2 (without the abelian factor); leading coefficient = number of components, degree = delta")
for g,pats in ((2,[(1,1),(2,)]),(3,[(1,1,1,1),(2,1,1),(2,2),(3,1),(4,)]),(4,[(1,)*6,(2,1,1,1,1),(2,2,2),(3,3),(6,)])):
    for ks in pats:
        f,p=EK(ks); r=EL(ks)
        print("  g=%d orders of q %-20s Q_K: %-28s components %d (2g-2=%d), degree %d (2g-3=%d) | Q_L: %s, components %d, degree %d"%(
            g,tuple(2*k for k in ks),str(f),p.LC(),2*g-2,p.degree(),2*g-3,sp.factor(r.as_expr()),r.LC(),r.degree()))
# B. Q_K, simple zeros: toric model. Hyperplane {sum x_k = 1/2} in R^nu with the walls x_k in Z, modulo {n in Z^nu: sum n = 0}.
#    Component F_i: chamber n_k < x_k < n_k+1 with sum n_k = -i, i=0..nu-1. Intersection numbers by localization at the vertices
#    (weights u_k = xi_k-xi_j and -u_k at the vertex x_k in Z, k != j; only the torus is used: the C^*-action which scales Omega
#    does not commute with the translations. A first run with hbar not 0 gave non-integral numbers for this reason.)
def inter(nu):
    xi=[Fr(p) for p in (0,3,10,31,97,211,401,997)][:nu]; hb=Fr(0)
    M=[[Fr(0)]*nu for _ in range(nu)]
    # chambers through the vertex v: x_k=v_k (k != j), x_j=1/2-sum v: n_j=floor(x_j), n_k=v_k or v_k-1. Modulo translations: v=0 up to sum.
    for j in range(nu):
        S=[k for k in range(nu) if k!=j]           # translations of the lattice {sum n=0} (move x_j too) make v_k=0 for k in S
        for a in itertools.product((0,-1),repeat=nu-1):
            for b in itertools.product((0,-1),repeat=nu-1):
                c=Fr(1)
                for k,s,s2 in zip(S,a,b):
                    u=xi[k]-xi[j]
                    if s==s2: c*= (hb-u)/u if s==0 else u/(hb-u)   # normal weight / tangent weight
                M[-sum(a)][-sum(b)]+=c
    return M
print("B. simple zeros, Q_K: matrix (F_i.F_j) by localization")
for nu in (2,4,6,8):
    M=inter(nu); d=nu-1
    ok=all(x.denominator==1 for r in M for x in r); R=sp.Matrix([[int(x) for x in r] for r in M])
    g=sp.Matrix([(-1)**i for i in range(nu)]); v=R*g
    print("  nu=%d (g=%d): integral %s, symmetric %s, rank %d; F_0.F_0=%d, (-1)^delta chi(P^delta)=%d"%(nu,nu//2+1,ok,R==R.T,R.rank(),R[0,0],(-1)**d*nu))
    print("    M*g for g=sum(-1)^i F_i:",list(v),"; c2.md says proportional to (-1)^i binom(delta,i):",[(-1)**i*comb(d,i) for i in range(nu)])
    print("    g.g =",(g.T*R*g)[0])
