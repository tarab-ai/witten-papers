"""Theorem 2.1 and Corollary 2.2: independent tests on examples (Riemannian geometry, sphere packing).
B(n) = j_{n/2}^2 omega_n^(2/n); claim: lambda_1 V^(2/n) <= B(n); refined: <= B(n) theta^(2/n), theta = density at any point."""
import math, numpy as np
from scipy.optimize import brentq
from scipy.special import jv, yv, jvp, gammaln
rng = np.random.default_rng(5)
pi = math.pi
om = lambda n: math.exp(n/2*math.log(pi)-gammaln(n/2+1))
volS = lambda n: (n+1)*om(n+1)
def first(f, a, b, m=20000):
    x = np.linspace(a, b, m); y = f(x); i = np.where(y[:-1]*y[1:] < 0)[0]
    return brentq(f, x[i[0]], x[i[0]+1], xtol=1e-14)
import functools
j = functools.lru_cache(None)(lambda nu: first(lambda t: jv(nu, t), nu+1e-3, nu+15))
B = lambda n: j(n/2)**2*om(n)**(2/n)
rows = []
def test(name, n, lam, V, th=1.):
    q = lam*V**(2/n)/(B(n)*th**(2/n)); rows.append((q, name, n, lam*V**(2/n)))
# flat tori of the densest known lattices: lambda V^(2/n) = 4 pi^2 gamma_n (Hermite constants / best known)
gam = {1:1, 2:(4/3)**.5, 3:2**(1/3), 4:2**.5, 5:8**.2, 6:(64/3)**(1/6), 7:64**(1/7), 8:2, 12:4/3**.5, 16:2*2**.5, 24:4}
for n, g in gam.items(): test("torus of densest known lattice", n, 4*pi**2*g, 1)
for n in (1,2,3,4,7,8,24,100): test("round sphere", n, n, volS(n))
for n in (2,3,4,7,8,24): test("real projective space", n, 2*(n+1), volS(n)/2)
for m in (1,2,3,4,10,50): test("CP^m", 2*m, 4*(m+1), pi**m/math.factorial(m))
for m in (1,2,3,10): test("HP^m", 4*m, 8*(m+1), pi**(2*m)/math.factorial(2*m+1))
test("Cayley plane", 16, 48, math.factorial(3)/math.factorial(11)*pi**8)     # curvature 1..4, volume 6 pi^8/11!
# S^3/Gamma, Gamma binary polyhedral, right action: first invariant harmonic degree
for nm, o, k in (("T*",24,6),("O*",48,8),("I*",120,12)): test("S^3/"+nm, 3, k*(k+2), volS(3)/o)
for q in (2,3,4,5,8,50): test(f"lens space L({q},1)", 3, min(8, q*(q+2)) if q > 1 else 3, volS(3)/q)
# products scaled to equal lambda
def prod(name, parts):
    n = sum(p[0] for p in parts); V = 1
    for d, lam, v in parts: V *= v*lam**(d/2)
    test(name, n, 1, V)
P3 = (3, 168, volS(3)/120); S = lambda n: (n, n, volS(n)); T = lambda n: (n, 4*pi**2*gam[n], 1)
prod("S^3/I* x T^4(D4)", [P3, T(4)]); prod("S^3/I* x S^3/I* x S^1", [P3, P3, T(1)]); prod("S^2 x S^5", [S(2), S(5)]); prod("S^3 x T^4", [S(3), T(4)]); prod("T^2 x T^5", [T(2), T(5)])
prod("S^2 x S^2", [S(2), S(2)])
# singular quotients S^n/G; density 1/|stabiliser| at one point with orbit of N points -> theta/|G|: V/theta = vol(S^n)/N
def orb(name, n, k, N): test(name+f" (N={N})", n, k*(k+n-1), volS(n)/N)
orb("S^2/T refined", 2, 3, 4); orb("S^2/O refined", 2, 4, 6); orb("S^2/I refined", 2, 6, 12)
orb("S^3/W(D4) refined", 3, 4, 8) ; orb("S^3/W(F4) refined", 3, 6, 24); orb("S^3/W(H4) refined", 3, 12, 120)
orb("S^7/W(E8) refined", 7, 8, 240); orb("S^23/Co0 refined", 23, 12, 196560)
print("ratio lambda_1 V^(2/n) / bound, largest first; must be <= 1")
for q, nm, n, x in sorted(rows, reverse=True): print(f"  {q:.5f}  n={n:3d}  {nm:38s} lambda V^(2/n) = {x:.4f}")
assert max(rows)[0] <= 1+1e-12
print("n=3: S^3/I* %.4f, densest lattice torus %.4f, bound %.4f" % (168*(volS(3)/120)**(2/3), 4*pi**2*2**(1/3), B(3)))

# exact first radial eigenvalue for a step density: theta = 1 on (0,a), t on (a,b), 0 after; no grid.
def exact(n, a, t):
    b = ((1-a**n)/t+a**n)**(1/n); m = n/2-1                      # volume = unit ball
    def D(k):
        f = lambda r: r**-m*jv(m, k*r); fp = lambda r: -k*r**-m*jv(m+1, k*r)
        g = lambda r: r**-m*yv(m, k*r); gp = lambda r: -k*r**-m*yv(m+1, k*r)
        det = f(a)*gp(a)-fp(a)*g(a)                              # match value and flux t*phi' = f'
        c1 = (f(a)*gp(a)-fp(a)/t*g(a))/det; c2 = (f(a)*fp(a)/t-fp(a)*f(a))/det
        return c1*fp(b)+c2*gp(b)
    return first(D, 1e-2, j(n/2)*1.05+1, 800)/j(n/2)
print("exact radial eigenvalue / ball, step densities: must be < 1")
for n in (2,3,7,8,24):
    w = max((exact(n, a, t), a, t) for a in np.linspace(.05,.999,16) for t in np.linspace(.02,.999,16))
    print("  n=%d: largest %.8f at a=%.3f t=%.3f" % ((n,)+w))

# equality in the refined form: disc of angle 2 pi/3 with the edge glued antipodally (closed singular surface, n=2, theta=1/3)
dj = lambda m: first(lambda t: jvp(m, t), .5, 20)
print("glued cone: radial %.4f, odd sector (Dirichlet, m=3) %.4f, even sector (Neumann, m=6) %.4f -> lambda_1 = radial, equality" % (j(1), first(lambda t: jv(3,t),1,12), dj(6)))
print("density 1 version, gluing antipodally: radial %.4f, Neumann m=2 %.4f -> no equality" % (j(1), dj(2)))
print("G2: sqrt(bound) n=7: %.4f; with an A1 point (theta=1/2): %.4f; with an E8 point (1/120): %.4f" % (B(7)**.5, B(7)**.5*2**(-1/7), B(7)**.5*120**(-1/7)))
