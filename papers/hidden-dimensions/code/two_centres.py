"""Pure mathematics (spectral geometry, Ric >= 0).
Two-centre test, Section 5.3: the 'Neumann-Bessel two-point kernel'.
For two centres p, q at distance d (R = 1, V = omega_n) it gives joint data
   rho0(s,t) = density of (d_p, d_q),  rho1(s,t) = rho0 * mean of <grad d_p, grad d_q>,
   rho0 = mu(s) mu(t) [1/omega + sum_k Phi_k F_k(s) F_k(t) / c_k],
   rho1 = mu(s) mu(t) sum_k Phi_k F_k'(s) F_k'(t) / (beta_k^2 c_k),   Phi_k = F_k(d),
F_k the radial Neumann eigenfunctions of the unit ball (F_k(0) = 1, beta_k = k-th zero of J_{n/2}),
mu(s) = n omega s^{n-1}, c_k = int_B F_k^2 = n omega F_k(1)^2 / 2.
Checks: (1) agreement with the Euclidean triangle law where s + d <= 1; (2) rho0 >= 0 on
T_d = {|s-t| <= d <= s+t} and rho0 -> 0 off T_d as K grows; (3) |rho1| <= rho0;
(4) the lowest eigenvalues of the 2-D form  int (h_s^2 + h_t^2 + 2 c h_s h_t) rho0  against  Var_rho0(h),
for all functions h(s,t), compared with j^2 = beta_1^2.
Marginals, the Laplacian comparison (with equality) and the bound for sums f(s)+g(t) are exact."""
import math, sys, numpy as np
from scipy.special import jv, gamma
from scipy.optimize import brentq
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from scipy.sparse.csgraph import connected_components

def setup(n, K):
    nu = n / 2; om = math.pi ** (n / 2) / gamma(n / 2 + 1)
    x = np.linspace(0.5, math.pi * (K + n) + 10, 200 * (K + n)); y = jv(nu, x)
    idx = np.where(np.sign(y[:-1]) * np.sign(y[1:]) < 0)[0][:K]
    b = np.array([brentq(lambda z: jv(nu, z), x[i], x[i + 1], xtol=1e-13) for i in idx])
    C = gamma(n / 2) * 2 ** (n / 2 - 1)
    F = lambda r: C * np.outer(b, np.maximum(r, 1e-12)) ** (1 - n / 2) * jv(n / 2 - 1, np.outer(b, np.maximum(r, 1e-12)))
    dF = lambda r: -b[:, None] * C * np.outer(b, np.maximum(r, 1e-12)) ** (1 - n / 2) * jv(n / 2, np.outer(b, np.maximum(r, 1e-12)))
    ck = n * om * F(np.array([1.0]))[:, 0] ** 2 / 2
    return dict(n=n, om=om, b=b, F=F, dF=dF, ck=ck, w=1 - np.arange(K) / K)   # w: Fejer weights

def kernel(S, d, s, t):
    n, om, b, F, dF, ck, w = (S[k] for k in ('n', 'om', 'b', 'F', 'dF', 'ck', 'w'))
    Phi = F(np.array([d]))[:, 0]
    Fs, Ft, dFs, dFt = F(s), F(t), dF(s), dF(t)
    R0 = 1 / om + (Fs.T * (w * Phi / ck)) @ Ft
    R1 = (dFs.T * (w * Phi / (b ** 2 * ck))) @ dFt
    mu = lambda r: n * om * r ** (n - 1)
    return np.outer(mu(s), mu(t)) * R0, np.outer(mu(s), mu(t)) * R1

def euclid(n, s, d, t):   # density in t of |s e + d u|, u uniform on S^{n-1}
    x = (t * t - s * s - d * d) / (2 * s * d)
    if abs(x) >= 1: return 0.0
    return gamma(n / 2) / (math.sqrt(math.pi) * gamma((n - 1) / 2)) * (1 - x * x) ** ((n - 3) / 2) * t / (s * d)

def gap2d(S, d, N, thr=1e-6):
    h = 1.0 / N; mid = (np.arange(N) + 0.5) * h
    r0, r1 = kernel(S, d, mid, mid)
    SS, TT = np.meshgrid(mid, mid, indexing='ij')
    supp = (np.abs(SS - TT) <= d) & (SS + TT >= d) & (r0 > thr * r0.max())
    c = np.clip(r1 / np.where(supp, r0, 1), -1, 1)
    I, J = np.nonzero(supp); rho = r0[I, J]; cc = c[I, J]
    node = lambda i, j: i * (N + 1) + j
    G1 = np.array([[-1, -1], [1, 0], [0, 1]]) / h; G2 = -G1
    tris = [(G1, [node(I, J), node(I + 1, J), node(I, J + 1)]), (G2, [node(I + 1, J + 1), node(I, J + 1), node(I + 1, J)])]
    rows, cols, kv, mv = [], [], [], []
    Mloc = (np.ones((3, 3)) + np.eye(3)) / 12
    for G, nd in tris:
        for a in range(3):
            for e in range(3):
                ga, ge = G[a], G[e]
                kab = ga[0] * ge[0] + ga[1] * ge[1] + cc * (ga[0] * ge[1] + ga[1] * ge[0])
                rows.append(nd[a]); cols.append(nd[e]); kv.append(rho * h * h / 2 * kab); mv.append(rho * h * h / 2 * Mloc[a, e])
    rows, cols = np.concatenate(rows), np.concatenate(cols)
    Km = sp.csr_matrix((np.concatenate(kv), (rows, cols)), shape=((N + 1) ** 2,) * 2)
    Mm = sp.csr_matrix((np.concatenate(mv), (rows, cols)), shape=((N + 1) ** 2,) * 2)
    used = np.where(Mm.diagonal() > 0)[0]; Km, Mm = Km[used][:, used], Mm[used][:, used]
    nc, lab = connected_components(abs(Km) > 0, directed=False)
    keep = np.where(lab == np.argmax(np.bincount(lab)))[0]
    lost = 1 - Mm.diagonal()[keep].sum() / Mm.diagonal().sum()
    Km, Mm = Km[keep][:, keep], Mm[keep][:, keep]
    vals = np.sort(eigsh(Km, k=5, M=Mm, sigma=-1e-3, which='LM', return_eigenvectors=False))
    return vals, lost

if __name__ == '__main__':
    for n in [3, 7, 8]:
        S = setup(n, 3200); j2 = S['b'][0] ** 2
        print(f"n = {n}: j = beta_1 = {S['b'][0]:.6f}, j^2 = {j2:.4f}, a = -F_1(1) = {-S['F'](np.array([1.0]))[0,0]:.5f}, c_1/omega = {S['ck'][0]/S['om']:.6f}")
        # (1) Euclidean zone
        worst = 0
        for (d, s, t) in [(0.3, 0.4, 0.5), (0.3, 0.5, 0.35), (0.5, 0.3, 0.6), (0.2, 0.7, 0.6), (0.6, 0.35, 0.5), (0.8, 0.15, 0.75)]:
            r0, r1 = kernel(S, d, np.array([s]), np.array([t]))
            dens = r0[0, 0] / (n * S['om'] * s ** (n - 1)); cE = (s * s + t * t - d * d) / (2 * s * t)
            worst = max(worst, abs(dens / euclid(n, s, d, t) - 1), abs(r1[0, 0] / r0[0, 0] - cE))
        print(f"   (1) Euclidean zone s+d<=1: largest relative deviation from the triangle law and law of cosines (6 points, K=3200): {worst:.1e}")
        # (1b) Laplacian comparison at p, tested against K(s,t) >= 0: LHS = int (K_s rho0 + K_t rho1 + (n-1) K rho0 / s)
        #      must equal the outflow int K(1,t) rho0(1,t) dt >= 0 (exact identity for the series)
        rng = np.random.default_rng(1); xg, wg = np.polynomial.legendre.leggauss(1200); g = (xg + 1) / 2; wg = wg / 2
        S150 = setup(n, 150); dev = 0      # 150 modes, resolved by 1200 Gauss points
        for d in [0.4, 1.0]:
            r0, r1 = kernel(S150, d, g, g)
            for _ in range(3):
                s0, t0, wd = rng.uniform(0.2, 1.0), rng.uniform(0.2, 1.0), rng.uniform(0.15, 0.4)
                GS, GT = np.meshgrid(g, g, indexing='ij'); Kf = np.exp(-((GS - s0) ** 2 + (GT - t0) ** 2) / wd ** 2)
                Ks = -2 * (GS - s0) / wd ** 2 * Kf; Kt = -2 * (GT - t0) / wd ** 2 * Kf
                lhs = wg @ (Ks * r0 + Kt * r1 + (n - 1) * Kf * r0 / GS) @ wg
                r0e, _ = kernel(S150, d, np.array([1.0]), g)
                out = (np.exp(-((1 - s0) ** 2 + (g - t0) ** 2) / wd ** 2) * r0e[0]) @ wg
                dev = max(dev, abs(lhs - out) / out)
        print(f"   (1b) Laplacian comparison at p against 6 Gaussian K >= 0: |LHS - outflow|/outflow <= {dev:.1e} (150 modes, 1200 Gauss points)")
        # (2), (3)
        s = np.linspace(0.01, 0.99, 99); SS, TT = np.meshgrid(s, s, indexing='ij')
        for K in [800, 3200]:
            Sk = setup(n, K) if K != 3200 else S
            line = []
            for d in [0.1, 0.3, 0.5, 0.7, 0.9, 1.0]:
                r0, r1 = kernel(Sk, d, s, s)
                inT = (np.abs(SS - TT) < d - 0.03) & (SS + TT > d + 0.03)
                off = (np.abs(SS - TT) > d + 0.03) | (SS + TT < d - 0.03)
                line.append(f"d={d}: min {r0[inT].min()/r0[inT].max():.1e}, off {np.abs(r0[off]).max()/r0[inT].max():.1e}, max|c| {np.max(np.abs(r1[inT]/r0[inT])):.3f}")
            print(f"   (2,3) K={K}: (rho0 on T_d relative to its max; |rho0| off T_d; max |rho1/rho0| on T_d, margin 0.03)")
            for l in line: print("        " + l)
        # (4)
        for d in [0.1, 0.3, 0.6, 1.0]:
            for N in [100, 200]:
                vals, lost = gap2d(S, d, N)
                print(f"   (4) d={d}, grid {N}: 2-D eigenvalues / j^2 = {np.round(vals[1:5]/j2, 4)}  (mass dropped {lost:.0e})", flush=True)
