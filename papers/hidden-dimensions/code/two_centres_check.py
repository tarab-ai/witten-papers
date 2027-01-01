"""Pure mathematics (spectral geometry, Ric >= 0).
Section 5.3: independent check of two_centres.py (the Bessel-Neumann two-point law).
 1. n = 3 in closed form.  With U(t) = t f(t) the generalized translation is d'Alembert's formula for
    w_dd = w_ss on [0,1], odd at 0 and Robin U'(1) = U(1) at 1 (this is F'(1) = 0).  The Robin extension
    U~(1+y) = U(1-y) + 2 int_0^y e^{y-z} U(1-z) dz gives, for s + d > 1 and t > t* = 2 - s - d,
       rho0 = mu(s) t e^{s+d+t-2}/(s d),   rho1 = mu(s) (1-t)(s-1) e^{s+d+t-2}/(s^2 d),
    and the Euclidean law (with the law of cosines) for t < t*.  Checked here against the series of two_centres.py.
    Consequences (exact): rho0 >= 0, support in T_d, |rho1/rho0| = (1-s)(1-t)/(s t) < 1 in the reflected part.
 2. n = 7: the series equals the Euclidean law also where s + d > 1 but t < 2 - s - d (finite propagation speed).
 3. n = 7: scan of the reflected region t > 2 - s - d (fine grid, K = 3200): min rho0, max |rho1/rho0|.
 4. The 2-D problem: overlap of the two lowest discrete eigenvectors with F_1(s), F_1(t); grid 300 at d = 0.1."""
import sys, math, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0] or '.')
import two_centres
from two_centres import setup, kernel, euclid
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from scipy.sparse.csgraph import connected_components

def closed3(s, d, t):
    om = 4 * math.pi / 3; mu = 4 * math.pi * s * s
    ts = 2 - s - d
    if t < abs(s - d) or t > min(1, s + d): return 0.0, 0.0
    if s + d > 1 and t > ts:
        e = math.exp(s + d + t - 2)
        return mu * t * e / (s * d), mu * (1 - t) * (s - 1) * e / (s * s * d)
    r0 = mu * t / (2 * s * d); return r0, r0 * (s * s + t * t - d * d) / (2 * s * t)

print("1. n = 3: closed form against the series (K = 3200, Fejer)")
S3 = setup(3, 3200); worst = 0
for d in [0.3, 0.6, 0.9, 1.0]:
    for s in [0.5, 0.75, 0.95]:
        for t in np.linspace(0.05, 0.99, 48):
            ts = 2 - s - d
            if min(abs(t - ts), abs(t - abs(s - d)), abs(t - (s + d))) < 0.04: continue   # away from jumps / edges
            a0, a1 = closed3(s, d, t)
            if a0 == 0: continue
            r0, r1 = kernel(S3, d, np.array([s]), np.array([t]))
            worst = max(worst, abs(r0[0, 0] / a0 - 1), abs(r1[0, 0] - a1) / a0)
print(f"   largest relative deviation (rho0 and rho1, 4 x 3 x 48 points, reflected and Euclidean parts): {worst:.1e}")
mx = 0
for d in np.linspace(0.02, 1, 50):
    for s in np.linspace(0.005, 1, 200):
        for t in np.linspace(0.005, 1, 200):
            a0, a1 = closed3(s, d, t)
            if a0 > 0: mx = max(mx, abs(a1) / a0)
print(f"   closed form, 50 x 200 x 200 points of T_d up to the edges: max |rho1/rho0| = {mx:.6f}")

print("2. n = 7: Euclidean law where s + d > 1 but t < 2 - s - d")
S7 = setup(7, 3200); worst = 0
for (d, s, t) in [(0.5, 0.7, 0.3), (0.5, 0.7, 0.5), (0.5, 0.7, 0.7), (0.9, 0.5, 0.5), (0.9, 0.5, 0.55), (0.8, 0.6, 0.45), (1.0, 0.4, 0.7)]:
    if not (s + d > 1 and abs(s - d) < t < 2 - s - d): continue
    r0, r1 = kernel(S7, d, np.array([s]), np.array([t]))
    dens = r0[0, 0] / (7 * two_centres.math.pi ** 3.5 / two_centres.gamma(4.5) * s ** 6)
    cE = (s * s + t * t - d * d) / (2 * s * t)
    dev = max(abs(dens / euclid(7, s, d, t) - 1), abs(r1[0, 0] / r0[0, 0] - cE)); worst = max(worst, dev)
    print(f"   d={d} s={s} t={t}: rel. dev. {dev:.1e}")

print("3. n = 7: reflected region t > 2 - s - d, fine scan")
for d in [0.1, 0.3, 0.6, 0.9, 1.0]:
    s = np.linspace(max(1 - d, 0.005) + 1e-3, 0.999, 120); t = np.linspace(0.005, 0.999, 400)
    r0, r1 = kernel(S7, d, s, t)
    SS, TT = np.meshgrid(s, t, indexing='ij')
    reg = (TT > 2 - SS - d + 0.01) & (np.abs(SS - TT) < d - 0.005)
    if reg.sum() == 0: print(f"   d={d}: empty"); continue
    print(f"   d={d}: points {reg.sum()}, min rho0/max = {r0[reg].min()/r0.max():.2e}, max |rho1/rho0| = {np.max(np.abs(r1[reg]/r0[reg])):.4f}")

print("4. 2-D eigenvectors")
def gap2d_vec(S, d, N, thr=1e-6):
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
    Km, Mm = Km[keep][:, keep], Mm[keep][:, keep]; idx = used[keep]
    xs, ys = (idx // (N + 1)) * h, (idx % (N + 1)) * h
    vals, vecs = eigsh(Km, k=4, M=Mm, sigma=-1e-3, which='LM')
    o = np.argsort(vals); vals, vecs = vals[o], vecs[:, o]
    # Rayleigh quotient of the exact eigenfunctions F_1(s) +- F_1(t) in the same discretisation
    F1 = lambda r: S['F'](np.asarray(r))[0]
    out = []
    for sgn in [+1, -1]:
        u = F1(xs) + sgn * F1(ys); one = np.ones_like(u)
        u = u - (one @ (Mm @ u)) / (one @ (Mm @ one)) * one
        out.append((u @ (Km @ u)) / (u @ (Mm @ u)))
    # overlap of the span of the two lowest eigenvectors with span{F1(s), F1(t)} (M-orthogonal projection)
    B = np.column_stack([F1(xs), F1(ys)]); one = np.ones(len(xs))
    for k in range(2): B[:, k] -= (one @ (Mm @ B[:, k])) / (one @ (Mm @ one)) * one
    Q = B @ np.linalg.solve(B.T @ (Mm @ B), np.eye(2))
    ov = []
    for k in range(2):
        v = vecs[:, k]; pv = B @ (Q.T @ (Mm @ v)); ov.append(float((pv @ (Mm @ pv)) / (v @ (Mm @ v))))
    return vals, out, ov
j2 = S7['b'][0] ** 2
for d, N in [(0.1, 200), (0.1, 300), (0.3, 200), (1.0, 200)]:
    vals, rq, ov = gap2d_vec(S7, d, N)
    print(f"   n=7 d={d} grid {N}: eigenvalues/j^2 = {np.round(vals/j2, 4)}; discrete Rayleigh quotients of F1(s)+F1(t), F1(s)-F1(t): {np.round(np.array(rq)/j2, 4)}; overlap of lowest two with span(F1(s),F1(t)): {np.round(ov, 4)}", flush=True)
