# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, rank 2, any genus). It has nothing to do with
# cryptography, code-breaking or security.
#
# Test of forms.md (version 4), Lemma 5.1a (b), in the linear model of its proof.
# Random forests of necks: leaves (even clusters of P), inner thick pieces, some of them "ground" (no conservation law).
# B = all flows; N(u)^2 = |phi|^2 + sum L_n |phi_n|^2 (the first term models N^0); Y_P = flows with 0 at all leaves;
# Y' = flows with 0 at the closed leaves (random subset). |u|_# = N(y(u)) + max|leaf values|, y = N-projection to Y_P.
# Claim: sup |y'(u)|_#/|u|_# is bounded uniformly in L_n (here up to 1e8), y' = N-projection to Y'.
# Control: the same quotient for the norm N of a unit leaf value, which must grow like L^{1/2}.
import numpy as np
rng = np.random.default_rng(5)
def null(A, n):
    if A.shape[0] == 0: return np.eye(n)
    u, s, vt = np.linalg.svd(A); r = int((s > 1e-10).sum()); return vt[r:].T
def orth(Q, W):
    """basis of span Q, orthonormal for diag(W)"""
    if Q.shape[1] == 0: return Q
    q, r = np.linalg.qr(np.sqrt(W)[:, None]*Q); return q/np.sqrt(W)[:, None]
def trial(Lmax):
    k = rng.integers(2, 7)                       # leaves
    m = rng.integers(1, 6)                       # inner pieces, piece 0 = root
    par = [None]+[int(rng.integers(0, j)) for j in range(1, m)]
    att = [int(rng.integers(0, m)) for _ in range(k)]
    ground = rng.random(m) < 0.3
    ne = k+m-1                                   # edges: leaves 0..k-1, then piece j -> par[j]: k+j-1
    rows = []
    for v in range(m):
        if ground[v]: continue
        r = np.zeros(ne)
        for i in range(k):
            if att[i] == v: r[i] += 1
        for j in range(1, m):
            if par[j] == v: r[k+j-1] += 1
            if j == v: r[k+j-1] -= 1
        rows.append(r)
    A = np.array(rows).reshape(len(rows), ne)
    L = 10**(rng.random(ne)*np.log10(Lmax)); W = 1+L
    B = null(A, ne)
    if B.shape[1] == 0: return None
    closed = rng.random(k) < 0.5
    def sub(zero): 
        E = np.zeros((len(zero), ne)); E[np.arange(len(zero)), zero] = 1
        return null(np.vstack([A, E]), ne)
    YP = orth(sub(list(range(k))), W); Y1 = orth(sub([i for i in range(k) if closed[i]]), W)
    P = lambda Q: Q@(Q.T*W)
    y, y1 = P(YP), P(Y1)
    # maximize |y1 u|_# / |u|_# : unit ball of # in B = {N(y u) <= 1} x {leaf values <= 1}: test extreme directions
    V = B-y@B; 
    # lifts: for each admissible leaf vector the element of least norm
    best = 0; ctrl = 0
    def sharp(u): return np.sqrt((W*(y@u)**2).sum())+np.abs(u[:k]).max()
    for _ in range(60):
        c = rng.normal(size=B.shape[1]); u = B@c
        # normalize the two parts separately, all combinations
        a = y@u; b = u-a
        na = np.sqrt((W*a*a).sum()); nb = np.abs(b[:k]).max()
        for (al, be) in ((1, 0), (0, 1), (1, 1), (1, -1)):
            w = np.zeros(ne)
            if na > 1e-9: w = w+al*a/na
            if nb > 1e-9: w = w+be*b/nb
            s = sharp(w)
            if s < 1e-9: continue
            best = max(best, sharp(y1@w)/s)
        if nb > 1e-9: ctrl = max(ctrl, np.sqrt((W*b*b).sum())/nb)
    return best, ctrl
print("Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.")
print("Lemma 5.1a (b), linear model: sup of |y'(u)|_#/|u|_# over random forests, against the size of the logarithms L_n")
for Lmax in (1e1, 1e2, 1e4, 1e6, 1e8):
    r = [x for x in (trial(Lmax) for _ in range(1500)) if x]
    print("  L_n <= %.0e: sup ratio %.2f    (control: sup N(u)/|leaf values| for u in V: %.1e, L^{1/2} = %.0e)" %
          (Lmax, max(x[0] for x in r), max(x[1] for x in r), Lmax**0.5))
