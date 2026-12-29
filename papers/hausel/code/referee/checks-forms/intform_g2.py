# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). Nothing to do with cryptography, code-breaking or security.
# Referee check: intersection form on H_c^6(M), genus 2, rank 2, odd degree, fixed determinant, by localization.
# Fixed components: N (stable bundles = intersection of two quadrics in P^5, h = alpha, int h^3 = 4, c(TN) = (1+h)^6/(1+2h)^2)
# and F = 16-fold cover of C (one zero of phi: L -> L'K, deg L = 1, deg L' = 0). H_c^6 is Sp-invariant and invariant under the
# 2-torsion points; the invariant even part of H^*(N)+H^*(F) is 1,h,h^2,h^3 and 1,eta (6 classes).
# On F x C: c_1(L'L^{-1}) = -sigma + eta + xi - u, xi^2 = -4 eta sigma. End_0: beta = (eta-u)^2, alpha = 3 eta - u (from -c^2 = 2 alpha sigma+..-beta).
# On N: alpha = h, beta = -h^2 (p_1(N) = 2(g-1)beta).
import sympy as sp
h,e,u=sp.symbols('h e u')
def tN(p): return sp.expand(sp.series(sp.expand(p),h,0,4).removeO()) if p!=0 else 0
c=sp.series((1+h)**6/(1+2*h)**2,h,0,4).removeO(); c1,c2,c3=[sp.expand(c).coeff(h,i) for i in (1,2,3)]
print("c(TN) =",sp.expand(c),"; Euler number of N =",4*c3," p_1 =",sp.expand(c1**2-2*c2),"h^2")
eN=u**3-c1*h*u**2+c2*h**2*u-c3*h**3                     # e(T^*N with weight u)
# normal bundle of F, from T' = -chi(End_0 E) = 1+(2+2e)exp(e-u)+2e exp(u-e) and T' + e^u T'^*
eF=sp.expand((u**2-4*u*e)*(1+2*e/u)*(4*u**2-8*u*e)*u); eF=sum(eF.coeff(e,i)*e**i for i in (0,1))
def I(pN,pF):
    a=sp.series(pN/eN,h,0,4).removeO(); b=sp.series(pF/eF,e,0,2).removeO()
    return sp.simplify(4*sp.expand(a).coeff(h,3)+16*sp.expand(b).coeff(e,1))
al=(h,3*e-u); be=(-h**2,u**2-2*u*e); one=(sp.Integer(1),)*2; U=(u,u)
mul=lambda *f:(sp.expand(sp.prod([x[0] for x in f])),sp.expand(sp.prod([x[1] for x in f])))
low=[mul(U,U),mul(al,U),mul(al,al),be]                  # degree 4 part of H_T (all lower degrees are contained after multiplication by u)
V=[(u**3,0),(h*u**2,0),(h**2*u,0),(h**3,0),(0,u**3),(0,e*u**2)]
A=sp.Matrix([[I(p[0]*v[0],p[1]*v[1]) for v in V] for p in low]); A=A.subs(u,1); K=A.nullspace()
print("rank of the conditions",A.rank(),"; dim H_c^6 =",len(K),"(known 2)")
vec=[(sum(k[i]*V[i][0] for i in range(6)),sum(k[i]*V[i][1] for i in range(6))) for k in K]
G=sp.Matrix(len(K),len(K),lambda i,j:I(sp.expand(vec[i][0]*vec[j][0]),sp.expand(vec[i][1]*vec[j][1]))); print("intersection matrix:",G.tolist(),"; rank",G.rank())
