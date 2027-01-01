"""Pure mathematics (spectral geometry, Ric >= 0).
Three-point test of the Bessel-Neumann law of two_centres.py, made symmetric (Section 5.3):
the triple law of (d(x,p), d(x,q), d(p,q)) for x, p, q independent in a 'space' with V = omega,
   Pi(s,u,r) = mu(s) mu(u) mu(r) [1/omega + sum_k F_k(s) F_k(u) F_k(r) / c_k]    (mass omega^2 for fixed x),
and the mean cosine of the angle at the vertex x (sides s = d(x,p), u = d(x,q), opposite side r = d(p,q)),
   cbar(s,u;r) = [sum_k F_k(r) F_k'(s) F_k'(u) / (beta_k^2 c_k)] / [1/omega + sum_k F_k(r) F_k(s) F_k(u) / c_k],
which is forced by equality in the Laplacian comparison (combine, Prop. 2.1 (b)).
Checks:
 A. Pi is symmetric, >= 0, Euclidean for perimeter s+u+r < 2 (finite propagation), supported in triangles.
 B. Vertex-angle test (three-point positivity at the vertex x).  The law has profile delta_1 at every point, so on a
    manifold the directions to p and q seen from x would be independent and uniform: Law(cos | s,u) = psi_n,
    psi_n(c) ~ (1-c^2)^((n-3)/2).  The data must then admit a coupling (c, r) with c ~ psi_n and E[c | r] = cbar(r)
    (Strassen: Law(cbar(R)) <= psi_n in convex order).  Tested: E[cbar(R)] = 0 and the call functions.
 C. Necessary condition of the flat chart (second order, delta_1 at x forces Hess(d_x^2/2) = g): r <= r_E(c), so
    cbar(r) <= c_E(r) = (s^2+u^2-r^2)/(2su); and an LP for the full coupling with c <= c_E(r) on a grid.
Series: Fejer weights, K modes.  n = 3 is compared with the closed form of two_centres_check.py."""
import math, sys, time, numpy as np
from scipy.special import jv, gamma
from scipy.optimize import brentq, linprog
from scipy import sparse

def setup(n, K):
    nu = n / 2; om = math.pi ** nu / gamma(nu + 1)
    x = np.linspace(0.5, math.pi * (K + n) + 10, 200 * (K + n)); y = jv(nu, x)
    idx = np.where(np.sign(y[:-1]) * np.sign(y[1:]) < 0)[0][:K]
    b = np.array([brentq(lambda z: jv(nu, z), x[i], x[i + 1], xtol=1e-14) for i in idx])
    C = gamma(nu) * 2 ** (nu - 1)
    def F(r):
        z = np.outer(b, np.maximum(r, 1e-12)); return C * z ** (1 - nu) * jv(nu - 1, z)
    def dF(r):
        z = np.outer(b, np.maximum(r, 1e-12)); return -b[:, None] * C * z ** (1 - nu) * jv(nu, z)
    ck = n * om * F(np.array([1.0]))[:, 0] ** 2 / 2
    return dict(n=n, om=om, b=b, F=F, dF=dF, ck=ck, w=1 - np.arange(K) / K)

def mu(S, r): return S['n'] * S['om'] * r ** (S['n'] - 1)

def vertex(S, s, u, r):
    """R0(r) = Pi/(mu mu mu) and R1(r) for fixed vertex sides s, u; r a vector."""
    b, ck, w = S['b'], S['ck'], S['w']
    Fs, Fu = S['F'](np.array([s]))[:, 0], S['F'](np.array([u]))[:, 0]
    dFs, dFu = S['dF'](np.array([s]))[:, 0], S['dF'](np.array([u]))[:, 0]
    Fr = S['F'](r)
    R0 = 1 / S['om'] + (w * Fs * Fu / ck) @ Fr
    R1 = (w * dFs * dFu / (b ** 2 * ck)) @ Fr
    return R0, R1

def euclid_cond(n, s, u, r):
    """Euclidean density of r given vertex sides s, u (angle law psi_n)."""
    x = (s * s + u * u - r * r) / (2 * s * u)
    cn = gamma(n / 2) / (math.sqrt(math.pi) * gamma((n - 1) / 2))
    return np.where(np.abs(x) < 1, cn * np.clip(1 - x * x, 0, None) ** ((n - 3) / 2) * r / (s * u), 0.0)

def psi_calls(n, kap, m=20001):
    c = np.linspace(-1, 1, m); wt = np.clip(1 - c * c, 0, None) ** ((n - 3) / 2); wt[0] = wt[-1] = 0 if n > 3 else wt[0]
    wt = wt / np.trapezoid(wt, c)
    return np.array([np.trapezoid(np.clip(c - k, 0, None) * wt, c) for k in kap])

def rgrid(s, u, m):
    lo, hi, fr = abs(s - u), 1.0, 2 - s - u
    pts = [lo] + ([fr] if lo < fr < hi else []) + [hi]
    rs, ws = [], []
    g, gw = np.polynomial.legendre.leggauss(m)
    for a, bb in zip(pts[:-1], pts[1:]):
        rs.append(a + (bb - a) * (g + 1) / 2); ws.append(gw * (bb - a) / 2)
    return np.concatenate(rs), np.concatenate(ws)

def law(S, s, u, m=800):
    r, wr = rgrid(s, u, m)
    R0, R1 = vertex(S, s, u, r)
    dens = mu(S, r) * R0 * mu(S, s) * mu(S, u) / (mu(S, s) * mu(S, u) * S['om'])   # density of r given (s,u): mu(r) R0 / 1 ... normalised below
    dens = mu(S, r) * R0
    return r, wr, dens, R1 / R0

def coupling_lp(n, r, wr, dens, cb, s, u, mc=161, slack=0.0):
    """LP: pi(r_i, c_j) >= 0, row sums = weights of r_i, column sums = psi_n, row means = cbar_i, pi = 0 where c_j > c_E(r_i) + slack."""
    # coarsen r to bins of equal mass
    p = np.clip(dens * wr, 0, None); p = p / p.sum()
    nb = 120; cum = np.cumsum(p); edges = np.searchsorted(cum, np.linspace(0, 1, nb + 1)[1:-1])
    groups = np.split(np.arange(len(r)), edges)
    P = np.array([p[g].sum() for g in groups]); keep = P > 0; groups = [g for g, k in zip(groups, keep) if k]; P = P[keep]
    CB = np.array([(p[g] * cb[g]).sum() for g in groups]) / P
    RE = np.array([r[g].max() for g in groups])          # worst (largest) r in the bin
    cE = (s * s + u * u - RE ** 2) / (2 * s * u)
    c = np.linspace(-1, 1, mc); h = c[1] - c[0]
    q = np.clip(1 - c * c, 0, None) ** ((n - 3) / 2) if n > 3 else np.ones_like(c)
    q = q / q.sum()
    I, J = len(P), len(c)
    allowed = (c[None, :] <= cE[:, None] + slack + 1e-12)
    idx = np.argwhere(allowed); nv = len(idx); col = np.arange(nv)
    A_row = sparse.csr_matrix((np.ones(nv), (idx[:, 0], col)), shape=(I, nv))
    A_col = sparse.csr_matrix((np.ones(nv), (idx[:, 1], col)), shape=(J, nv))
    A_mean = sparse.csr_matrix((c[idx[:, 1]], (idx[:, 0], col)), shape=(I, nv))
    A = sparse.vstack([A_row, A_col, A_mean]).tocsr()
    bvec = np.concatenate([P, q, P * CB])
    # minimise total violation: add slack variables e+ e- on all equalities, minimise their sum
    m_eq = A.shape[0]
    Aeq = sparse.hstack([A, sparse.eye(m_eq), -sparse.eye(m_eq)]).tocsr()
    cost = np.concatenate([np.zeros(nv), np.ones(2 * m_eq)])
    res = linprog(cost, A_eq=Aeq, b_eq=bvec, bounds=(0, None), method='highs')
    return res.fun, h

if __name__ == '__main__':
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 3200
    t0 = time.time()
    for n in [3, 7]:
        S = setup(n, K); om = S['om']
        print(f"n = {n}: K = {K} modes (Fejer), j = {S['b'][0]:.6f}, omega = {om:.6f}")
        # A. symmetry, positivity, Euclidean zone, support
        rng = np.random.default_rng(0); dev_sym = dev_eu = 0; neg = 0; off = 0; ntest = 0
        for _ in range(400):
            s, u, r = rng.uniform(0.03, 1.0, 3)
            R0a, _ = vertex(S, s, u, np.array([r])); R0b, _ = vertex(S, r, s, np.array([u])); R0c, _ = vertex(S, u, r, np.array([s]))
            dev_sym = max(dev_sym, abs(R0a[0] - R0b[0]) / abs(R0a[0]) , abs(R0a[0] - R0c[0]) / abs(R0a[0]))
            tri = abs(s - u) + 0.02 < r < s + u - 0.02
            dens = mu(S, r) * R0a[0]
            if tri and s + u + r < 1.98:
                e = euclid_cond(n, s, u, r)
                dev_eu = max(dev_eu, abs(dens / e - 1)); ntest += 1
            if not (abs(s - u) - 0.02 < r < s + u + 0.02): off = max(off, abs(dens))
        print(f"   A. symmetry of Pi under permutations: max rel. dev. {dev_sym:.1e} (400 random triples)")
        print(f"   A. Euclidean law for perimeter < 2 (margin 0.02, {ntest} triples): max rel. dev. {dev_eu:.1e}")
        print(f"   A. |density| off the triangles (margin 0.02): max {off:.1e}")
        mn = 1e9
        for s in np.linspace(0.02, 1, 50):
            for u in np.linspace(0.02, 1, 50):
                lo, hi = abs(s - u) + 0.01, min(1, s + u) - 0.01
                if hi <= lo: continue
                r = np.linspace(lo, hi, 60); R0, _ = vertex(S, s, u, r)
                e = euclid_cond(n, s, u, np.minimum(r, s + u - 1e-9)).max()
                mn = min(mn, (mu(S, r) * R0).min() / max(e, 1e-300) if e > 0 else 1)
        print(f"   A. min over 50x50x60 grid inside the triangles (margin 0.01) of density / max Euclidean density at (s,u): {mn:.2e}")
        # B, C. vertex-angle test
        kap = np.linspace(-1, 1, 401); Upsi = psi_calls(n, kap)
        worst_cx = -1; worst_mean = 0; worst_flat = -1; rows = []
        grid = [(s, u) for s in np.linspace(0.1, 1.0, 19) for u in np.linspace(0.1, 1.0, 19) if s + u > 1.0 + 1e-9 and u >= s]
        for (s, u) in grid:
            r, wr, dens, cb = law(S, s, u)
            p = dens * wr; mass = p.sum(); p = p / mass
            mean = (p * cb).sum()
            UL = np.array([(p * np.clip(cb - k, 0, None)).sum() for k in kap])
            gap = (UL - Upsi).max()                      # > 0 means convex order fails
            cE = (s * s + u * u - r * r) / (2 * s * u)
            flat = (cb - cE)[r > 2 - s - u + 1e-3].max() if (r > 2 - s - u + 1e-3).any() else -1
            worst_cx = max(worst_cx, gap); worst_mean = max(worst_mean, abs(mean)); worst_flat = max(worst_flat, flat)
            rows.append((s, u, mass, mean, gap, flat, (p * cb * cb).sum()))
        print(f"   B. vertex test on {len(grid)} pairs (s,u), s+u > 1 (for s+u <= 1 the law is exactly Euclidean):")
        print(f"      max |E cbar(R)| = {worst_mean:.1e} (must be 0);  max_kappa [E(cbar-k)+ - E_psi(c-k)+] = {worst_cx:.2e} (must be <= 0)")
        print(f"      max E[cbar^2] over the grid = {max(x[6] for x in rows):.4f}  (psi_n has 1/n = {1/n:.4f})")
        print(f"      mass of the r-law (must be 1): min {min(x[2] for x in rows):.6f}, max {max(x[2] for x in rows):.6f}")
        print(f"   C. flat chart, necessary: max over reflected r of cbar - c_E = {worst_flat:.2e} (must be <= 0)")
        sel = [(0.6, 0.6), (0.6, 0.9), (0.8, 0.8), (0.9, 0.9), (0.55, 1.0), (1.0, 1.0)]
        for (s, u) in sel:
            r, wr, dens, cb = law(S, s, u)
            viol, h = coupling_lp(n, r, wr, dens, cb, s, u)
            viol2, _ = coupling_lp(n, r, wr, dens, cb, s, u, slack=10.0)
            print(f"   C. LP coupling at (s,u) = ({s},{u}): least total violation with c <= c_E(r): {viol:.2e}; without it: {viol2:.2e} (grid step {h:.3f})")
        if n == 3:
            # closed form check of cbar in the reflected part: -(1-s)(1-u)/(su)
            dv = 0
            for (s, u) in [(0.6, 0.7), (0.8, 0.9), (0.95, 0.5)]:
                r = np.linspace(2 - s - u + 0.03, 0.97, 20); R0, R1 = vertex(S, s, u, r)
                dv = max(dv, np.abs(R1 / R0 + (1 - s) * (1 - u) / (s * u)).max())
            print(f"   n = 3: cbar in the reflected part against -(1-s)(1-u)/(su): max dev {dv:.1e}")
        print(f"   time {time.time() - t0:.0f} s", flush=True)
