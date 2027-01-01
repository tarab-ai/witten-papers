# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# kappa in C = C_inf - kappa z^-2 for the cone on CP^3, q = 1, by two routes whose two ends are known exactly; only the interpolation between the ends is chosen.
import numpy as np
from scipy.integrate import quad
from scipy.special import beta
pi = np.pi
print("Route A: resistance of Q for the unbroken gauge field, x in units of L0 = 4 pi z^2/M11.  Inside: M2 mass pi r^2 T = mu mb x, r = sqrt(mb x), R = 2/r; outside sigma = 1 + 2 c1/x (eft.out)")
c1 = .2252; mb = 1/.7603; out = {}
def khat(sig): f = lambda u: 2*u*(1/(u**3*np.sqrt(mb))-1/(u**4*sig(u*u))); return quad(f,0,1,limit=400)[0]+quad(f,1,np.inf,limit=400)[0]          # x = u^2
forms = (("sharp: sigma = max(1, sqrt(mb/x))", lambda x: max(1.,np.sqrt(mb/x))),
         ("sigma^4 = 1 + 8 c1/x + (mb/x)^2   (both ends)", lambda x: (1+8*c1/x+(mb/x)**2)**.25),
         ("sigma^8 = 1 + 16 c1/x + (mb/x)^4  (both ends)", lambda x: (1+16*c1/x+(mb/x)**4)**.125),
         ("sigma^2 = 1 + mb/x                (inner end, outer 1.5 c1)", lambda x: np.sqrt(1+mb/x)))
for n,f in forms: out[n] = khat(f)/(4*pi); print("   %-62s kappa = %.4f" % (n,out[n]))
print("Route B: P(M) = d ln|Phi|^2/dM, M = moment map = tension/2 pi of the wrapped M5-brane (units M11 = 1).  A change of the long-distance exchange by dC adds 16 pi^3 dC to P")
p = -pi/4*beta(-.75,1.5); v = 2*pi**2/3
a_in = .75*p/(2*pi**2)*((2*pi)**6/v)**.75; nu = 16*pi**4; a_out = nu**(2/3)/1.44225
print("   small M (cone, Bryant-Salamon): P = %.3f M^(-1/4) - 16 pi^3 kappa z^-2;   large M (7d Yang-Mills, harmonic map): P = %.3f z^(2/3) M^(-1/3)" % (a_in,a_out))
r0 = np.linspace(1.5,6,20001); M = v*r0**4/(2*pi)**6; phi = M**.25/a_in; C = (M-phi)/M**2/(16*pi**3); print("   check of the first coefficient: bound C >= %.4f at r0 = %.2f (constant-c: 0.1881 at 2.56)" % (C.max(), r0[C.argmax()]))
mm, ph = 25.99736, 4.25017; print("   check of the second: phi/(1.44225 m^(1/3)) at m = 26.0 in unequal_angles_1.0_0.2.out: %.4f" % (ph/1.44225/mm**(1/3)))
Ms = (a_out/a_in)**12; s1 = Ms**.25; w = 16*pi**3
print("   the two end formulas are equal at M = %.3f z^8, r0 = %.2f z^2 (L0 = 12.57 z^2); for larger M the cone formula is the larger one: P - P_cone < 0 there, the sign of -kappa" % (Ms, ((2*pi)**6*Ms/v)**.25))
Mx = ((a_out/3)/(a_in/4))**12; ksharp = (a_in*Mx**-.25-a_out*Mx**(-1/3))/w
print("   -P' = smaller of the two end formulas: kappa = %.4f" % ksharp); out['B min'] = ksharp
for a in (1.,2.,4.): k = a/6/s1*a_in/w; out['B %g' % a] = k; print("   P = cone x (1 + %.0f u + u^2)^(-1/6), u = (M/%.3f)^(1/4): kappa = %.4f%s" % (a,Ms,k,"   [= (1+u)^(-1/3)]" if a == 2 else ""))
val = sorted(out.values()); print("all: smallest %.3f, median %.3f, largest %.3f;  the note: 0.061, allowed 0.030-0.121" % (val[0], np.median(val), val[-1]))
