"""Theoretical physics (extra dimensions).
Friedmann-Witten (hep-th/0211269): V_X = kappa^2/(8 pi G_N), kappa^2 = alpha^3 L^3/(4 pi M_GUT^9), L = 4 q sin^2(5 pi w/q) for Q = S^3/Z_q.
With m1 V_X^(1/7) <= 8.7235 * 5^(-1/7) (SU(5) locus):  m1 <= 6.932 (32 pi^2 G_N M_GUT^9/(alpha^3 L^3))^(1/7)."""
import math
GN = 1/1.22089e19**2; c = 8.72350*5**(-1/7)
def m1(L, a=.04, M=2e16): return c*(32*math.pi**2*GN*M**9/(a*L)**3)**(1/7)
for q in range(2, 13):
    v = sorted({round(4*q*math.sin(5*math.pi*w/q)**2, 3) for w in range(1, q) if 5*w % q})
    print(f"q={q:2d}  " + "  ".join(f"L={L}: {m1(L):.1e} GeV" for L in v))
print("alpha=0.2, M_GUT=8e16, L=8: %.1e GeV" % m1(8, .2, 8e16))
