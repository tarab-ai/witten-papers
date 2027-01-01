# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# Assumption (i): kappa = -phi''/2 is largest at zero field.  Weaker assumption (i'): -d^2K/dX^2 is largest at X = 0, X = |Phi|^2, K = X - G X^2 + ...
# For small brane angles (harmonic maps R^3 -> H^2) (i') is a theorem (cone-of-the-10.md). Here: numerical check, and the bound that (i') alone gives.
# From (i'): m(X) = X K_X >= X - 2 G X^2, so with q = phi/m at one point: 2G >= (1-q)/(m (2-q)^2).
import sys, os, re; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize_scalar
pi = np.pi; here = os.path.dirname(os.path.abspath(__file__))
print("== 1. small angles, data of small_angle_0.05.out")
d = np.array([[float(z) for z in l.split()] for l in open(here+"/small_angle_0.05.out") if re.match(r"^\s+-?\d+\.\d\d\s", l)])
x, m, ph, y = d[:,0], d[:,1], d[:,2], d[:,3]
# normalisation X = c e^x with m/X -> 1: ln(m/X) = -int y dX/..., start value from m = X - 2 G X^2 at the first point
G2 = 1/(2*pi**.5); X0 = (1-np.sqrt(1-4*G2*m[0]))/(2*G2); X = X0*np.exp(x-x[0]); P = m/X
print("  X         K_X       -K_XX      -K_XX/(2G)")
mk = y*P**2
for a in range(0, len(x), 3): print("  %9.4g  %.5f  %.5f  %.4f" % (X[a], P[a], mk[a], mk[a]/G2))
print("  -K_XX decreasing: %s ; bound from (i') at every point, largest (1-q)/(m(2-q)^2)/(2G) = %.3f ; with the large-m form of phi: %.3f" %
      (bool((np.diff(mk) < 0).all()), ((1-ph/m)/(m*(2-ph/m)**2)).max()/G2, max((1-q)/(M*(2-q)**2) for M in np.linspace(1.8,40,4000) for q in [1.4423*M**(-2/3)])/G2))
print("== 2. the two bounds in general: phi/m = q = b/x")
def best(b, pw, mu1, weak):                     # mu = mu1 x^pw
    f = lambda z: -(1-b/z)/(mu1*z**pw)/((2-b/z)**2 if weak else 1); r = minimize_scalar(f, bounds=(b, 12), method='bounded', options=dict(xatol=1e-10)); return -r.fun, r.x
T = (2*pi)**-2; T5 = (2*pi)**-5; p = 2.74581225
for nm, v in (("cone on CP^3", 2*pi**2/3), ("cone on SU(3)/U(1)^2", pi**2/2)):
    mu1 = T5*v/(2*pi)*(1/(2*T*p))**(4/3)
    for w, t in ((0, "(i) "), (1, "(i')")):
        b, z = best(4/3, 4/3, mu1, w); r0 = (z/(2*T*p))**(1/3)
        ex = ["%.3f" % ((1-4/3/zz)/(mu1*zz**(4/3))/((2-4/3/zz)**2 if w else 1)/2/(8*pi**3)) for zz in [2*T*p*r**3 for r in (3,3.5,4)]]
        print("  %-22s %s: C >= %.4f at r0 = %.2f ; at r0 = 3, 3.5, 4: %s" % (nm, t, b/2/(8*pi**3), r0, ", ".join(ex)))
r0, r1 = best(1.5, 1.5, 1, 0)[0], best(1.5, 1.5, 1, 1)[0]
print("  type IIA: weaker bound / bound = %.4f, so I/I_low' = %.2f - %.2f over the 16 triples of moduli_metric.out" % (r1/r0, 2.546*r0/r1, 2.924*r0/r1))
