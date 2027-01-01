"""Mathematics (geometry, sphere packing).
Claim: closed n-manifold, Ric >= 0, volume V:  lambda_1 <= j^2 (omega_n/V)^(2/n), j = first zero of J_{n/2}.
(1) numbers; (2) the inequality behind it on random non-increasing volume densities; (3) direct radial eigenvalue; (4) known spaces."""
import math, numpy as np
from scipy.optimize import brentq
from scipy.special import jv, gamma
from scipy.linalg import eigh_tridiagonal
rng = np.random.default_rng(0)
def zero(nu):
    x = np.linspace(nu+1e-3, nu+12, 4000); y = jv(nu, x); i = np.where(y[:-1]*y[1:] < 0)[0][0]
    return brentq(lambda t: jv(nu, t), x[i], x[i+1], xtol=1e-14)
om = lambda n: math.pi**(n/2)/gamma(n/2+1)
print("(1) upper bound B_n for sqrt(lambda_1) V^(1/n), and the best flat torus known (densest lattice)")
gam = {1:1, 2:(4/3)**.5, 3:2**(1/3), 4:2**.5, 5:8**.2, 6:(64/3)**(1/6), 7:64**(1/7), 8:2, 24:4}
for n, g in gam.items():
    print(f"  n={n:2d}  B = {zero(n/2)*om(n)**(1/n):8.4f}   torus {2*math.pi*g**.5:8.4f}   ratio {zero(n/2)*om(n)**(1/n)/(2*math.pi*g**.5):.4f}")
print("(2) test function: min over 20000 random densities of  k^2 Var(F) - int F'^2  (must be >= 0), scaled")
for n in (2, 3, 7, 8):
    k = zero(n/2); N = 4000; r = (np.arange(N)+.5)*3/N; dr = 3/N; nu = n/2-1
    F = np.where(r < 1, jv(nu, k*np.minimum(r, 1))/(k*np.minimum(r, 1))**nu, jv(nu, k)/k**nu); F0 = 1/(2**nu*gamma(nu+1)); F = F/F0
    dF = np.where(r < 1, -jv(nu+1, k*r)*k/(k*r)**nu/F0, 0)
    worst = 9
    for _ in range(20000):
        m = rng.integers(1, 5); s = np.sort(rng.uniform(.02, 1, m))*3; p = rng.dirichlet(np.ones(m)*rng.choice([.2, 1, 5]))
        s = s/np.sum(p*s**n)**(1/n)                       # volume equal to the unit ball
        if s[-1] > 3: continue
        th = np.sum(p[:, None]*(r[None] < s[:, None]), 0)*r**(n-1)*dr
        worst = min(worst, (k*k*(np.sum(F*F*th)-np.sum(F*th)**2/np.sum(th)) - np.sum(dF**2*th))/(k*k*np.sum(th)))
    print(f"  n={n}: {worst:.2e}")
print("(3) n=7: largest first radial eigenvalue over 3000 random densities / that of the ball")
def radial(th, R, n, N=600):
    h = R/N; r = (np.arange(N)+.5)*h; w = th(r)*r**(n-1); e = np.arange(1, N)*h; we = np.minimum(th(e-h/2), th(e+h/2))*e**(n-1)
    d = np.zeros(N); d[:-1] += we; d[1:] += we
    return eigh_tridiagonal(d/w/h**2, -we/np.sqrt(w[:-1]*w[1:])/h**2, select='i', select_range=(1, 1))[0][0]
ball = radial(lambda r: np.ones_like(r), 1, 7); print("  ball:", round(ball**.5, 4), "expected", round(zero(3.5), 4)); best = 0
for _ in range(3000):
    m = rng.integers(2, 5); s = np.sort(rng.uniform(.3, 1, m)); p = rng.dirichlet(np.ones(m)); s = s/np.sum(p*s**7)**(1/7)
    best = max(best, radial(lambda r: np.sum(p[:, None]*(r[None] < s[:, None]), 0), s[-1], 7)/ball)
print("  largest ratio", round(best, 4))
print("(4) other spaces, n=7: round S^7 %.3f" % (7**.5*(math.pi**4/3)**(1/7)))
print("(5) same as Levenshtein's packing bound: density <= j^n/((n/2)!^2 4^n): n=7 gives %.5f, E7 has %.5f" % (zero(3.5)**7/(gamma(4.5)**2*4**7), math.pi**3/105))
print("(6) the inequality in exact form (no grid): min over 200000 random measures of int F G dnu - n (int G dnu)^2, int s^n dnu = 1; and pointwise steps")
for n in (1, 2, 3, 7, 8, 24):
    k = zero(n/2); mu = n/2-1; c = 2**mu*gamma(mu+1)
    phi = lambda r: c*jv(mu, k*r)/(k*r)**mu
    a = -phi(1.); F = lambda s: np.where(s < 1, phi(np.minimum(s, 1)), -a)
    G = lambda s: np.where(s < 1, c*s**n*jv(mu+1, k*np.minimum(s, 1))/(k*np.minimum(s, 1))**(mu+1), -a*(s**n-1)/n)
    s = np.linspace(1e-3, 1, 100001); E = G(s)+a*(s**n-1)/n
    step = (E.max() < 1e-12, (E+a/n).min() > -1e-12, ((F(s)+a)*G(s)).min() > -1e-12, a > 0)
    w = 9
    for m in (2, 3, 5, 9):
        t = rng.uniform(1e-2, 1, (50000, m)); p = rng.dirichlet(np.ones(m)*.5, 50000); t = t/np.sum(p*t**n, 1)[:, None]**(1/n)
        w = min(w, np.min(np.sum(p*F(t)*G(t), 1) - n*np.sum(p*G(t), 1)**2))
    print(f"  n={n:2d}: smallest value {w:.1e}; steps hold: {all(step)}")
