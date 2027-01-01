"""Pure mathematics (spectral geometry, Ric >= 0).
n = 3, exact closed form of the reflected part (two_centres_check.py): given vertex sides (s,u), s+u > 1,
the r-density on [r_f, 1], r_f = 2-s-u, is r e^{s+u+r-2}/(s u) and the mean cosine is c_R = -(1-s)(1-u)/(s u).
Test of the LP of three_front.py on these exact data, and of the explicit coupling of Theorem 5.6 (iii) (pairs y, 2c_R - y at
r = r_E(y), the excess with the uniform law on the middle interval)."""
import sys, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0] or '.')
from three_front import lp

for (s, u) in [(0.6, 0.6), (0.8, 0.8), (0.6, 0.9)]:
    rf = 2 - s - u; cs = (s * s + u * u - rf * rf) / (2 * s * u); cR = -(1 - s) * (1 - u) / (s * u); cE1 = (s * s + u * u - 1) / (2 * s * u)
    tot = 0.5 * (1 + cs)
    for (nb, nc) in [(100, 201), (200, 401), (400, 801)]:
        edges = np.linspace(rf, 1, nb + 1); P = []
        for a, b in zip(edges[:-1], edges[1:]):
            x, w = np.polynomial.legendre.leggauss(20); r = a + (b - a) * (x + 1) / 2
            P.append(((b - a) / 2 * w * r * np.exp(s + u + r - 2) / (s * u)).sum())
        P = np.array(P); mass = P.sum(); P = P / mass
        lo = (s * s + u * u - edges[1:] ** 2) / (2 * s * u); hi = (s * s + u * u - edges[:-1] ** 2) / (2 * s * u)
        CB = np.full(nb, cR)
        print(f"(s,u)=({s},{u}) exact data, {nb} bins x {nc} angles: mass {mass:.6f} (psi: {tot:.6f}); "
              f"LP conservative {lp(3, None, P, CB, lo, hi, cs, nc, False):.2e}, liberal {lp(3, None, P, CB, lo, hi, cs, nc, True):.2e}", flush=True)
    # explicit coupling: check the excess density r e^{sigma-2}/(su) - r/(su) >= 0 and the mass identity
    r = np.linspace(rf, 1, 10001); exc = r * np.exp(s + u + r - 2) / (s * u) - r / (s * u)
    print(f"   explicit coupling: min excess density {exc.min():.3e} (>= 0); excess mass {np.trapezoid(exc, r):.6f} = c_E(1) - c_R = {cE1 - cR:.6f}")
