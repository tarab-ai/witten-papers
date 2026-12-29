# Context (true and complete): pure mathematics, Hodge theory on hyperkaehler manifolds (test of an argument in Hausel's conjecture on known examples). Nothing to do with cryptography.
r"""Referee's test of analysis-3.md, Section 3, on spaces where the answer is known.
(1) Taub-NUT, V = 1+1/r, g = V(dr^2 + r^2 dOmega) + V^(-1) sigma^2, sigma = dpsi + cos(theta) dphi. alpha = d(f sigma), f = r/(r+1), is closed, anti-self-dual or self-dual, L^2, and exact on every shell.
    dalpha = 0 and all closed forms are exact in degree 2, so Steps 1 and 3 and (T) are no obstacle; the theorem is false; so (P) must fail.
    Least primitive on {s<r<2s}: averaging over SU(2) x U(1) leaves (f+c) sigma + e(r) dr, and d of it is alpha only for c = 0. So |beta| >= |f sigma|. The ratio |beta|/(s |alpha|) must grow.
(2) M = C x E and M = (C x E)/+-1, flat, h = z or z^2, proper, N = 1: F has no summand at 0, no L^2 harmonic form. The norms of the generators of the cohomology of the shells of C x E are s^(N+i-l), as
    used in Step 1, also for l > 2N and for the exponent 0, where |x_i| = 0 follows because the norm of alpha on the shells tends to 0 (a bound would not be enough).
(3) the resolution of the second space (ALG, fibre D4^ over 0): H^2 = span of the 5 components of the fibre D4^ over 0, intersection matrix = - affine Cartan matrix. (T) fails with rank 4, and Remark 2 of the draft gives 4 L^2 harmonic
    forms: the number of Hausel, Hunsicker, Mazzeo for ALG spaces (image of H^2_c in H^2).
(4) Witt condition in Lemma 2: for a link of EVEN dimension 2 (T^2) the boundary term is a constant != 0; for odd dimension it vanishes like r (1+|log r|^(1/2)) at worst."""
import numpy as np
from scipy.integrate import quad
from sympy import symbols,sqrt,integrate,Matrix,log,limit,simplify,Rational as R,oo
ok=True
f=lambda r:r/(r+1); V=lambda r:1+1/r
def I(h,a,b): return quad(h,a,b,epsabs=0,epsrel=1e-11)[0]                                    # volume V r^2 dr, constants omitted
rat=[]
for s in (1e1,1e2,1e3,1e4,1e5):
    a=np.sqrt(I(lambda r:2/(r+1)**4*V(r)*r*r,s/2,4*s)); b=np.sqrt(I(lambda r:f(r)**2*V(r)*V(r)*r*r,s,2*s)); rat.append(b/(s*a)); print("Taub-NUT, s = %6.0e: |alpha| on the shell %.3e, least |beta| %.3e, |beta|/(s|alpha|) = %.3e"%(s,a,b,rat[-1]))
grow=np.diff(np.log10(rat)); print("   the loss grows like s^%.3f: (P) fails, as it must"%grow[-1]); ok&=abs(grow[-1]-1)<.01
r,s=symbols('r s',positive=True)
print("C x E: generators on the shell {s<r<2s}, |form|^2 integrated:")
for name,l,i,dens in (("1",0,0,1),("dtheta",1,0,r**-2),("dx",1,1,1),("dtheta dx",2,1,r**-2),("dx dy",2,2,1),("dtheta dx dy",3,2,r**-2)):
    n=simplify(integrate(dens*r,(r,s,2*s))); e=simplify(n/s**(2*(1+i-l))); good=not e.has(s); ok&=good; print("   %-13s l = %d, i = %d: %s, exponent N+i-l = %d right: %s"%(name,l,i,n,1+i-l,good))
C=-2*Matrix.eye(5)
for k in range(1,5): C[0,k]=C[k,0]=1
print("resolved orbifold: intersection form of the fibre over 0 has rank %d (of 5): im(H^2_c -> H^2) has dimension 4, (T) fails, 4 harmonic forms"%C.rank()); ok&=C.rank()==4
x=symbols('x',positive=True); lims=[limit(x**R(m+1,2)*(1+x**R(1-m,2)+sqrt(-log(x))),x,0) for m in (1,3,5,7)]; print("Lemma 2 (b), harmonic parts, m = 1,3,5,7: limits",lims); ok&=all(v==0 for v in lims)
print("ALL AS EXPECTED" if ok else "SOMETHING DIFFERS")
