# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# First correction to the long-distance exchange OUTSIDE the cone region, from the F^4/|phi| term of 7d Yang-Mills (one loop of W bosons = classical two-centre metric).
# Units l = 1/M11 = 1; L0 = 4 pi z^2;  sigma = conductivity of Q for the unbroken gauge field (1 = flat, 1/A^2-type enhancement means smaller sigma r^2).
import numpy as np
from scipy.integrate import quad
pi = np.pi; g2 = 2*(2*pi)**4
print("1. coefficient of E^4/|phi|: one loop (4 pi)^(-7/2) Gamma(1/2) = %.8f ; D6 probe, (2 pi)^3/(16 (2 pi)^6) = %.8f ; 1/(128 pi^3) = %.8f" % ((4*pi)**-3.5*np.sqrt(pi), (2*pi)**-3/16, 1/(128*pi**3)))
def t8(F): F2 = F@F; return np.trace(F2@F2)-.25*np.trace(F2)**2                   # mixed tensor F^M_N, normalised to E^4 for one electric component
def quadr(M, e):                                                                  # second-order part in the electric field e of t8 in the background d_i phi_j = M_ij
    def F(s):
        f = np.zeros((7,7)); f[0,1:4] = s*e; f[1:4,0] = s*e; f[1:4,4:7] = M; f[4:7,1:4] = -M.T; return f
    f1, f2, f0 = t8(F(.5)), t8(F(1.)), t8(F(0.)); return (16*(f1-f0)-(f2-f0))/3    # removes the e^4 part exactly
rng = np.random.default_rng(0); M = rng.normal(size=(3,3)); M = M+M.T; e = rng.normal(size=3)
print("2. quadratic form: %.6f = 2 e^2 tr M^2 - 4 e.M^2.e = %.6f" % (quadr(M,e), 2*e@e*np.trace(M@M)-4*e@M@M@e))
print("   => sigma = 1 + (L0/(4 |M x|)) (tr M^2 - 2 M^2)   [L0 = 4 pi l^3 mu];   for q = 0 it vanishes in the (1,-1) plane, as N = 2 supersymmetry demands")
def av(f): return quad(lambda c: quad(lambda ph: f(np.array([np.sqrt(1-c*c)*np.cos(ph),np.sqrt(1-c*c)*np.sin(ph),c])),0,pi/2)[0]*2/pi,0,1)[0]
print("3. resistance from radius x to infinity: R = 1/x - c1 L0/x^2;  one charged field (weight 1), 10 of SU(5) (weight sum over the 10 = 3/2), 5 (1/2)")
for q in (1.,.5,.25):
    M = np.diag([1.,q,-1-q]); inv = av(lambda n: 1/np.linalg.norm(M@n)); m1 = av(lambda n: np.linalg.norm(M@n)); c1 = av(lambda n: (np.trace(M@M)-2*n@M@M@n)/np.linalg.norm(M@n))/8
    print("   q = %.2f  <1/|Mn|> = %.4f  <|Mn|> = %.4f   kappa(sharp) = <1/|Mn|>/(4 pi) = %.4f   c1 = %.4f (one field), %.4f (10)   sigma ~ 1 + %.3f L0/x" % (q,inv,m1,inv/(4*pi),c1,1.5*c1,2*c1))
print("   c1 > 0: outside the crossover the resistance is BELOW the flat value, so this term increases C(infinity) - C(z), i.e. kappa")
