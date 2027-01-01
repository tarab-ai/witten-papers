# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.
# Checks for c2.md: 1. zero modes at a node; 2. energy of the test form does not depend on l = log rho; 3. values on the components.
import itertools, sympy as sp
from math import comb
from scipy.integrate import quad
import numpy as np
print("Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.")
print("1. linearized equations at phi_0 = diag(z,-z)dz, A_0 = 0: dbar psi+[a,phi_0] = 0, -d_z a+[phi_0^*,psi] = 0")
z,w,u,v=sp.symbols('z w u v')      # w = zbar
e=sp.exp(-2*z*w); f0=sp.diag(z,-z); f0s=sp.diag(w,-w)
psi=sp.Matrix([[0,u*e],[v*e,0]]); a=sp.Matrix([[0,-u*e],[v*e,0]])
c=lambda A,B:A*B-B*A
print("   first equation:",sp.simplify(psi.diff(w)+c(a,f0))==sp.zeros(2),"  second:",sp.simplify(-a.diff(z)+c(f0s,psi))==sp.zeros(2))
U,V=sp.symbols('U V',positive=True)  # |u|^2, |v|^2
br=sp.Matrix([[0,u*e],[v*e,0]]); brs=sp.Matrix([[0,sp.Symbol('vb')*e],[sp.Symbol('ub')*e,0]])
print("   [phi,phi^*]_11 at second order:",sp.factor(c(br,brs)[0,0]),"  (proportional to |u|^2-|v|^2)")
print("2. model V = l+1/(4 pi r), base R^3; test form: f = 1 for r < lam, 0 for r > 2lam, lam = 1/l; flux outside spread with density <= C r^-2, r < 1")
def energy(l,lam):
    V=lambda r:l+1/(4*np.pi*r)
    df=lambda r:1/lam if lam<r<2*lam else 0.0
    f=lambda r:1.0 if r<=lam else (0.0 if r>=2*lam else 2-r/lam)
    F=lambda r:1/(4*np.pi*r*r)
    A=quad(lambda r:4*np.pi*r*r*V(r)*df(r)**2,lam,2*lam)[0]
    B=quad(lambda r:4*np.pi*r*r*((1-f(r))*F(r))**2/V(r),lam,2*lam)[0]+quad(lambda s:4*np.pi*np.exp(3*s)*F(np.exp(s))**2/V(np.exp(s)),np.log(2*lam),0)[0]
    return A+B
for l in (10,1e2,1e3,1e4,1e6): print(f"   l = {l:9.0f}: energy with lam = 1/l: {energy(l,1/l):8.3f};   with lam = 0.1 (fixed): {energy(l,0.1):12.1f}")
print("3. components: vertices with signs. Q_K: chambers of {x_k not in Z} in {sum x_k = 1/2}, k = 1..nu, up to translations of sum 0; Q_L: Z^nu/{sum even}")
for nu in (2,3,4,5,6):
    d=nu-1; tot={}
    for j in range(nu):                                  # vertex: x_k = 0 for k != j, x_j = 1/2 (one for each j up to translations)
        for s in itertools.product((0,1),repeat=d):      # adjacent chamber: x_k in (0,1) (s=0) or (-1,0) (s=1); cap u- or v-disc
            lev=sum(s); sg=(-1)**sum(s)                  # cap integral at node 0: +1 on the side x>0, -1 on the side x<0
            tot[lev]=tot.get(lev,0)+sg
    print(f"   Q_K, nu={nu}: int_F_i G_-1 =",[tot[i] for i in range(nu)],"; expected nu(-1)^i C(delta,i):",[nu*(-1)**i*comb(d,i) for i in range(nu)],"; sum over the fibre",sum(tot.values()))
    # Q_L: nodes n in Z^nu/{sum even}: two; sign (-1)^{sum n}; chamber (0,1)^nu has 2^nu vertices; at x_k=0 cap +(-1)^0, at x_k=1 cap -(-1)^1
    val=sum(sp.prod([1 if t==0 else (-1)*(-1) for t in s]) for s in itertools.product((0,1),repeat=nu))
    print(f"   Q_L, nu={nu}: int over the two components: {val}, {-val}")
