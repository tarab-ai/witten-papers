"""Pure mathematics (spectral geometry, Ric >= 0).
Refined vertex tests for the symmetric Bessel-Neumann law (see three_points.py), reflected part only.
For vertex sides (s,u) with s+u > 1 the r-law splits at the front r_f = 2-s-u: below it the law is exactly Euclidean
(c = c_E(r) deterministic, using the angles c in [c_*, 1], c_* = c_E(r_f)); above it the reflected part.
 B'. convex order of the reflected cbar-law against psi_n restricted to [-1, c_*] (necessary and sufficient for a
     coupling with uniform independent directions, given the Euclidean part is deterministic).
 C'. flat chart (second order, equality case): cbar(r) <= c_E(r) on the reflected part, and the LP for a coupling with
     c <= c_E(r).  Convergence in the number K of modes."""
import sys, math, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0] or '.')
from three_points import setup, vertex, mu
from scipy.optimize import linprog
from scipy import sparse
from scipy.special import gamma

def psi(n, c):
    cn = gamma(n / 2) / (math.sqrt(math.pi) * gamma((n - 1) / 2))
    return cn * np.clip(1 - c * c, 0, None) ** ((n - 3) / 2)

def reflected(S, s, u, m=1200, cut=0.0):
    rf = 2 - s - u
    g, gw = np.polynomial.legendre.leggauss(m)
    a, b = rf + cut, 1.0
    r = a + (b - a) * (g + 1) / 2; wr = gw * (b - a) / 2
    R0, R1 = vertex(S, s, u, r)
    return r, wr * mu(S, r) * R0, R1 / R0

def tests(S, s, u, lp=False):
    n = S['n']; rf = 2 - s - u
    cs = (s * s + u * u - rf * rf) / (2 * s * u)
    r, p, cb = reflected(S, s, u)
    c = np.linspace(-1, cs, 4001); q = psi(n, c); Mpsi = np.trapezoid(q, c)
    mass = p.sum(); mean = (p * cb).sum() / mass; mpsi = np.trapezoid(q * c, c) / Mpsi
    kap = np.linspace(-1, cs, 301)
    UL = np.array([(p * np.clip(cb - k, 0, None)).sum() / mass for k in kap])
    Up = np.array([np.trapezoid(q * np.clip(c - k, 0, None), c) / Mpsi for k in kap])
    cE = (s * s + u * u - r * r) / (2 * s * u)
    i = np.argmax(cb - cE)
    out = dict(mass=mass, Mpsi=Mpsi, mean=mean, mpsi=mpsi, cx=(UL - Up).max(), flat=(cb - cE)[i], rflat=r[i] - rf)
    if lp:
        out['lp'] = lp_coupling(n, r, p / mass, cb, cE, c, q / q.sum())
    return out

def lp_coupling(n, r, p, cb, cE, c, q, nb=150, nc=301):
    # bins in r of equal mass; within a bin require c <= min c_E (largest r) : conservative
    cum = np.cumsum(p); edges = np.searchsorted(cum, np.linspace(0, 1, nb + 1)[1:-1])
    groups = [g for g in np.split(np.arange(len(r)), edges) if len(g)]
    P = np.array([p[g].sum() for g in groups]); CB = np.array([(p[g] * cb[g]).sum() for g in groups]) / P
    CE = np.array([cE[g].min() for g in groups])
    cc = np.linspace(c[0], c[-1], nc); qq = np.interp(cc, c, q); qq = qq / qq.sum()
    I, J = len(P), nc
    idx = np.argwhere(cc[None, :] <= CE[:, None] + 1e-12); nv = len(idx); col = np.arange(nv)
    A = sparse.vstack([sparse.csr_matrix((np.ones(nv), (idx[:, 0], col)), shape=(I, nv)),
                       sparse.csr_matrix((np.ones(nv), (idx[:, 1], col)), shape=(J, nv)),
                       sparse.csr_matrix((cc[idx[:, 1]], (idx[:, 0], col)), shape=(I, nv))]).tocsr()
    bvec = np.concatenate([P, qq, P * CB]); m = A.shape[0]
    Aeq = sparse.hstack([A, sparse.eye(m), -sparse.eye(m)]).tocsr()
    res = linprog(np.concatenate([np.zeros(nv), np.ones(2 * m)]), A_eq=Aeq, b_eq=bvec, bounds=(0, None), method='highs')
    return res.fun

if __name__ == '__main__':
    for n in [3, 7]:
        for K in [800, 1600, 3200]:
            S = setup(n, K)
            worst = dict(cx=-9, flat=-9, mean=0, massdev=0)
            for s in np.linspace(0.1, 1.0, 19):
                for u in np.linspace(0.1, 1.0, 19):
                    if u < s or s + u <= 1.02: continue
                    o = tests(S, s, u)
                    worst['cx'] = max(worst['cx'], o['cx']); worst['mean'] = max(worst['mean'], abs(o['mean'] - o['mpsi']))
                    worst['massdev'] = max(worst['massdev'], abs(o['mass'] - o['Mpsi']))
                    if o['flat'] > worst['flat']: worst['flat'] = o['flat']; worst['at'] = (round(s, 3), round(u, 3), round(o['rflat'], 4))
            print(f"n={n} K={K}: reflected part on {sum(1 for s in np.linspace(0.1,1,19) for u in np.linspace(0.1,1,19) if u>=s and s+u>1.02)} pairs (s,u):"
                  f" |mass - psi[-1,c*]| <= {worst['massdev']:.1e}, |mean - mean psi[-1,c*]| <= {worst['mean']:.1e},"
                  f" convex-order excess {worst['cx']:.1e}, max cbar - c_E = {worst['flat']:.2e} at (s,u,r-r_f) = {worst['at']}", flush=True)
        S = setup(n, 3200)
        for (s, u) in [(0.6, 0.6), (0.6, 0.9), (0.8, 0.8), (0.9, 0.9), (0.55, 1.0), (1.0, 1.0)]:
            o = tests(S, s, u, lp=True)
            print(f"   n={n} K=3200 (s,u)=({s},{u}): reflected mass {o['mass']:.5f} (psi: {o['Mpsi']:.5f}); LP least violation of a coupling with c <= c_E(r): {o['lp']:.2e}", flush=True)
