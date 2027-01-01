"""Pure mathematics (spectral geometry, Ric >= 0).
Structure of the reflected part of the symmetric Bessel-Neumann law near the front r_f = 2 - s - u (see three_flat.py):
ratio of the r-density to the Euclidean density, the mean cosine cbar(r), c_E(r), and the pairing value (c_* - 1)/2.
Then the flat-chart coupling LP of three_flat.py at increasing resolution, conservative (c <= min c_E over the bin) and
liberal (c <= max c_E over the bin); the true value lies between."""
import sys, math, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0] or '.')
from three_points import setup, vertex, mu, euclid_cond
from three_flat import psi, reflected
from scipy.optimize import linprog
from scipy import sparse

def lp(n, r, p, cb, cE_lo, cE_hi, cs, nc, liberal):
    c = np.linspace(-1, cs, nc); q = psi(n, c); q = q / q.sum()
    CE = cE_hi if liberal else cE_lo
    idx = np.argwhere(c[None, :] <= CE[:, None] + 1e-12); nv = len(idx); col = np.arange(nv); I = len(p)
    A = sparse.vstack([sparse.csr_matrix((np.ones(nv), (idx[:, 0], col)), shape=(I, nv)),
                       sparse.csr_matrix((np.ones(nv), (idx[:, 1], col)), shape=(nc, nv)),
                       sparse.csr_matrix((c[idx[:, 1]], (idx[:, 0], col)), shape=(I, nv))]).tocsr()
    bvec = np.concatenate([p, q, p * cb]); m = A.shape[0]
    Aeq = sparse.hstack([A, sparse.eye(m), -sparse.eye(m)]).tocsr()
    res = linprog(np.concatenate([np.zeros(nv), np.ones(2 * m)]), A_eq=Aeq, b_eq=bvec, bounds=(0, None), method='highs')
    return res.fun

if __name__ == '__main__':
    for n in [3, 7]:
        S = setup(n, 3200)
        for (s, u) in [(0.6, 0.6), (0.8, 0.8), (0.6, 0.9)]:
            rf = 2 - s - u; cs = (s * s + u * u - rf * rf) / (2 * s * u)
            print(f"n={n} (s,u)=({s},{u}): r_f = {rf:.3f}, c_* = {cs:.5f}, (c_*-1)/2 = {(cs - 1) / 2:.5f}, c_E(1) = {(s*s+u*u-1)/(2*s*u):.5f}")
            for dr in [0.002, 0.005, 0.01, 0.02, 0.05, 0.1, 0.2]:
                r = rf + dr
                if r >= 1: continue
                R0, R1 = vertex(S, s, u, np.array([r]))
                e = euclid_cond(n, s, u, np.array([r]))[0]
                cE = (s * s + u * u - r * r) / (2 * s * u)
                print(f"   r - r_f = {dr}: density / Euclidean = {mu(S, r) * R0[0] / e:.4f}, cbar = {R1[0] / R0[0]:.5f}, c_E = {cE:.5f}")
            for (nb, nc) in [(100, 201), (200, 401), (400, 801)]:
                r, p, cb = reflected(S, s, u, m=4000)
                p = np.clip(p, 0, None); p = p / p.sum()
                edges = np.linspace(rf, 1, nb + 1); P, CB, lo, hi = [], [], [], []
                for a, b in zip(edges[:-1], edges[1:]):
                    g = (r >= a) & (r < b)
                    if p[g].sum() <= 0: continue
                    P.append(p[g].sum()); CB.append((p[g] * cb[g]).sum() / p[g].sum())
                    lo.append((s * s + u * u - b * b) / (2 * s * u)); hi.append((s * s + u * u - a * a) / (2 * s * u))
                P, CB, lo, hi = map(np.array, (P, CB, lo, hi))
                v_con = lp(n, r, P, CB, lo, hi, cs, nc, False); v_lib = lp(n, r, P, CB, lo, hi, cs, nc, True)
                print(f"   LP {nb} r-bins x {nc} angles: least violation conservative {v_con:.2e}, liberal {v_lib:.2e}", flush=True)
