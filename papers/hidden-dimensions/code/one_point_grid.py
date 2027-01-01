"""The two small wrong-sign outputs of one_point.py (parts 2 and 3) are grid errors: same schemes, finer grids."""
import math, numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import jv, gamma
from scipy.optimize import brentq
def radial(th, R, n, N):
    h = R/N; r = (np.arange(N)+.5)*h; w = th(r)*r**(n-1); e = np.arange(1, N)*h; we = np.minimum(th(e-h/2), th(e+h/2))*e**(n-1)
    d = np.zeros(N); d[:-1] += we; d[1:] += we
    return eigh_tridiagonal(d/w/h**2, -we/np.sqrt(w[:-1]*w[1:])/h**2, select='i', select_range=(1, 1))[0][0]
n = 7
for N in (600, 2400, 9600):
    rng = np.random.default_rng(1); ball = radial(lambda r: np.ones_like(r), 1, n, N); best = 0
    for _ in range(3000 if N == 600 else 600):
        m = rng.integers(2, 5); s = np.sort(rng.uniform(.3, 1, m)); p = rng.dirichlet(np.ones(m)); s = s/np.sum(p*s**n)**(1/n)
        best = max(best, radial(lambda r: np.sum(p[:, None]*(r[None] < s[:, None]), 0), s[-1], n, N)/ball)
    print("part 3, N=%5d: largest ratio %.6f" % (N, best))
n = 2; k = brentq(lambda t: jv(1, t), 3, 4.5)
for N in (4000, 40000):
    rng = np.random.default_rng(2); r = (np.arange(N)+.5)*3/N; dr = 3/N; F = np.where(r < 1, jv(0, k*np.minimum(r, 1)), jv(0, k)); dF = np.where(r < 1, -k*jv(1, k*r), 0); worst = 9
    for _ in range(3000):
        m = rng.integers(1, 5); s = np.sort(rng.uniform(.02, 1, m))*3; p = rng.dirichlet(np.ones(m)*rng.choice([.2, 1, 5])); s = s/np.sum(p*s**n)**(1/n)
        if s[-1] > 3: continue
        th = np.sum(p[:, None]*(r[None] < s[:, None]), 0)*r**(n-1)*dr
        worst = min(worst, (k*k*(np.sum(F*F*th)-np.sum(F*th)**2/np.sum(th))-np.sum(dF**2*th))/(k*k*np.sum(th)))
    print("part 2, n=2, N=%5d: smallest %.2e" % (N, worst))
