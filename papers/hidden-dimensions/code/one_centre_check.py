"""Pure mathematics (spectral geometry, Ric >= 0).
Theorems 4.2 and 5.1: independent checks.
 A. constants: omega_n, j, m*, sphere and disc values of Theorem 2, 1.3884, 1.675, Levenshtein density.
 B. Theorem 1 with the construction of the paper: flat disc of radius 1-2eps, C-infinity convex rim
    (turning angle a smooth step), radial Neumann gap by ODE shooting (not finite elements).
 C. binary icosahedral group: first k with left-invariant harmonics on S^3 (character formula) -> 168.
 D. Theorem 2 tested on spaces with known lambda_1 and a known closed minimal hypersurface."""
import math, numpy as np
from scipy.special import jv, gamma
from scipy.optimize import brentq
from scipy.integrate import solve_ivp, quad

om = lambda n: math.pi ** (n / 2) / gamma(n / 2 + 1)
S = lambda k: 2 * math.pi ** ((k + 1) / 2) / gamma((k + 1) / 2)      # |S^k|
def jz(nu, k=1):
    x = np.linspace(0.3, 60, 60000); y = jv(nu, x); i = np.where(y[:-1] * y[1:] < 0)[0][k - 1]
    return brentq(lambda z: jv(nu, z), x[i], x[i + 1], xtol=1e-15)
mstar = lambda n: jz(n / 2) * om(n) ** (1 / n)

print("A. constants")
for n in [2, 3, 5, 6, 7, 8, 10]:
    disc = 2 * math.pi * om(n - 1) / om(n) ** ((n - 1) / n)
    sph = 2 * math.pi * S(n - 1) / S(n) ** ((n - 1) / n)
    print(f"  n={n}: j={jz(n/2):.6f} m*={mstar(n):.4f} disc={disc:.4f} ratio disc/m*={disc/mstar(n):.4f} sphere={sph:.4f}")
cross = [n for n in range(2, 61) if 2 * math.pi * om(n - 1) / om(n) ** ((n - 1) / n) < mstar(n)]
print(f"  dimensions 2..60 where the disc value is below m*: {cross[0]}..{cross[-1]}, count {len(cross)} (all from {cross[0]} on: {cross == list(range(cross[0], 61))})")
n = 7; print(f"  m*/2pi = {mstar(7)/(2*math.pi):.4f};  |S^6|/|S^7|^(6/7) = {S(6)/S(7)**(6/7):.4f}")
lev = jz(3.5) ** 7 / (4 ** 7 * gamma(4.5) ** 2); print(f"  Levenshtein density bound n=7: {lev:.4f};  m = 4 pi (Delta/omega)^(1/7) at Delta = lev: {4*math.pi*(lev/om(7))**(1/7):.4f}")
print(f"  density for m = 8.5828: {om(7)*(8.5828/(4*math.pi))**7:.5f};  E7 torus m=8.4565 -> density {om(7)*(8.4565/(4*math.pi))**7:.5f}")
print(f"  corollary: pi*sqrt(168) = {math.pi*math.sqrt(168):.4f};  per quotient sqrt(168) V/(2pi), V = 2pi^2/120: {math.sqrt(168)*2*math.pi**2/120/(2*math.pi):.4f}")

print("B. Theorem 1, C-infinity rim, shooting")
psi = lambda x: math.exp(-1 / x) if x > 0 else 0.0
step = lambda x: 0.0 if x <= 0 else (1.0 if x >= 1 else psi(x) / (psi(x) + psi(1 - x)))
Isin = quad(lambda x: math.sin(math.pi / 2 * step(x)), 0, 1, epsabs=1e-14)[0]
def profile(eps):
    r0 = 1 - 2 * eps; ell = eps / Isin          # rim arclength so that z goes from eps to 0
    def rho(s):
        if s <= r0: return s
        u = min((s - r0) / ell, 1.0)
        return r0 + ell * quad(lambda x: math.cos(math.pi / 2 * step(x)), 0, u, epsabs=1e-14)[0]
    return r0, ell, rho
def radial_gap(n, eps):
    r0, ell, rho = profile(eps); L = r0 + ell
    sg = np.linspace(r0, L, 4001); rg = np.array([rho(x) for x in sg])
    rr = lambda s: s if s <= r0 else np.interp(s, sg, rg)
    drr = lambda s: 1.0 if s <= r0 else math.cos(math.pi / 2 * step((s - r0) / ell))
    V = n * om(n) * (r0 ** n / n + np.trapezoid(rg ** (n - 1), sg))
    def shoot(lam):
        s0 = 1e-4; y0 = [1 - lam * s0 ** 2 / (2 * n), -lam * s0 / n]
        f = lambda s, y: [y[1], -lam * y[0] - (n - 1) * drr(s) / rr(s) * y[1]]
        sol = solve_ivp(f, [s0, L], y0, rtol=1e-11, atol=1e-13, max_step=ell / 50)
        return sol.y[1, -1]
    j = jz(n / 2); lo, hi = 0.5 * j * j, 1.0 * j * j / r0 ** 2 * 1.05
    xs = np.linspace(lo, hi, 25); vs = [shoot(x) for x in xs]
    i = [k for k in range(24) if vs[k] * vs[k + 1] < 0][0]
    lam = brentq(shoot, xs[i], xs[i + 1], xtol=1e-12)
    return lam, V, r0 + ell
for n in [3, 7]:
    for eps in [0.2, 0.05, 0.01, 0.002]:
        lam, V, L = radial_gap(n, eps)
        print(f"  n={n} eps={eps}: Lambda_p V^(2/n) -> sqrt = {math.sqrt(lam)*V**(1/n):.5f} (m* = {mstar(n):.5f}); V/omega = {V/om(n):.4f}; meridian length {L:.4f}")

print("C. binary icosahedral group: dim of invariants in Sym^k(C^2)")
classes = [(1, 0), (1, math.pi), (30, math.pi / 2), (20, math.pi / 3), (20, 2 * math.pi / 3),
           (12, math.pi / 5), (12, 3 * math.pi / 5), (12, 2 * math.pi / 5), (12, 4 * math.pi / 5)]
assert sum(c for c, _ in classes) == 120
def chi(k, th): return k + 1 if abs(math.sin(th)) < 1e-12 else math.sin((k + 1) * th) / math.sin(th)
def chi_(k, th):
    if abs(th) < 1e-12: return k + 1
    if abs(th - math.pi) < 1e-12: return (k + 1) * (-1) ** k
    return math.sin((k + 1) * th) / math.sin(th)
dims = [round(sum(c * chi_(k, th) for c, th in classes) / 120) for k in range(0, 31)]
print("  k: dim  ->", {k: d for k, d in enumerate(dims) if d})
k1 = min(k for k in range(1, 31) if dims[k]); print(f"  first k>0: {k1}, lambda_1(S^3/2I) = k(k+2) = {k1*(k1+2)}")

print("D. Theorem 2 tests: ratio lambda_1 / (4 pi^2 |Sigma|^2 / V^2), must be <= 1")
tests = []
for n in [2, 3, 4, 7]:
    tests.append((f"RP^{n}, Sigma = RP^{n-1} (one-sided)", 2 * (n + 1), S(n - 1) / 2, S(n) / 2))
    tests.append((f"S^{n}, Sigma = equator", n, S(n - 1), S(n)))
for L in [1.0, 2 * math.pi / math.sqrt(2), 6.0, 20.0]:
    lam = min(2.0, (2 * math.pi / L) ** 2)
    tests.append((f"S^2 x S^1(L={L:.3f}), Sigma = S^2 x pt", lam, 4 * math.pi, 4 * math.pi * L))
# CP^2, holomorphic curvature 4: lambda_1 = 12, V = pi^2/2, minimal geodesic sphere r = pi/3, area 2pi^2 sin^3 r cos r
r = math.pi / 3; tests.append(("CP^2 (FS), minimal geodesic sphere r=pi/3", 12.0, 2 * math.pi ** 2 * math.sin(r) ** 3 * math.cos(r), math.pi ** 2 / 2))
# S^3/2I with a minimal surface of the smallest area allowed by the corollary
for name, lam, A, V in tests:
    print(f"  {name:48s} ratio {lam / (4 * math.pi ** 2 * A ** 2 / V ** 2):.4f}")
