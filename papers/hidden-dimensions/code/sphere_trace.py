"""Remark 3.8. Test of the trace inequality
   (T)  sum_j f(sqrt(lambda_j)/2pi) >= V fhat(0)
on round unit spheres.

fhat(x) = phi(|x|), phi(r) = exp(-(r-s)^2/2w^2) + exp(-(r+s)^2/2w^2): an even smooth profile, so fhat is a
positive radial Schwartz function (the one-sided bump of trace_test.py is not smooth at 0; the difference is ~exp(-s^2/2w^2)).
f(rho) = F_n(kappa), kappa = 2 pi rho = sqrt(lambda).
Odd n: closed form by dimension walking, F_1(k) = 2 w sqrt(2pi) e^{-k^2 w^2/2} cos(k s),  F_{n+2} = -(2pi/k) dF_n/dk.
n = 2: Hankel transform F_2(k) = 2 pi int phi(r) J_0(k r) r dr by Gauss-Legendre (and checked with mpmath.quad).
Exact trace formula for S^3 with the shifted operator sqrt(Delta+1) (eigenvalues k = l+1, multiplicity k^2):
   sum_{k>=1} k^2 F_3(k) = 2 pi^2 [ phi(0) + 2 sum_{m>=1} ( phi(2 pi m) + 2 pi m phi'(2 pi m) ) ].
"""
import sympy as sp, mpmath as mp, numpy as np
from math import comb, gamma, pi
mp.mp.dps = 40
k, S, W = sp.symbols('k s w', positive=True)
F = {1: 2*W*sp.sqrt(2*sp.pi)*sp.exp(-k**2*W**2/2)*sp.cos(k*S)}
for n in (3, 5, 7):
    F[n] = sp.simplify(-(2*sp.pi/k)*sp.diff(F[n-2], k))
Fnum = {n: sp.lambdify((k, S, W), F[n], 'mpmath') for n in F}

def mult(l, n): return 1 if l == 0 else comb(l+n, n) - comb(l+n-2, n)
def volS(n): return 2*mp.pi**(mp.mpf(n+1)/2)/mp.gamma(mp.mpf(n+1)/2)
def phi(r, s, w): return mp.e**(-(r-s)**2/(2*w*w)) + mp.e**(-(r+s)**2/(2*w*w))
def F0(n, s, w):          # f(0) = int_{R^n} fhat = |S^{n-1}| int_0^inf phi r^{n-1} dr
    return 2*mp.pi**(mp.mpf(n)/2)/mp.gamma(mp.mpf(n)/2)*mp.quad(lambda r: phi(r, s, w)*r**(n-1), [0, s, s+30*w])

# n = 2: Gauss-Legendre on the bump
xg, wg = np.polynomial.legendre.leggauss(600)
def F2(kap, s, w):
    a, b = max(0., s-14*w), s+14*w
    r = (b-a)/2*xg + (a+b)/2
    from scipy.special import j0
    ph = np.exp(-(r-s)**2/(2*w*w)) + np.exp(-(r+s)**2/(2*w*w))
    return 2*pi*(b-a)/2*np.sum(wg*ph*j0(kap*r)*r)

def lhs(n, s, w, shifted=False, L=None):
    s, w = mp.mpf(s), mp.mpf(w)
    L = L or int(40/float(w)) + 40
    tot = mp.mpf(0)
    for l in range(L):
        kap = (l + mp.mpf(n-1)/2) if shifted else mp.sqrt(l*(l+n-1))
        if kap == 0: val = F0(n, s, w)
        elif n == 2: val = mp.mpf(F2(float(kap), float(s), float(w)))
        else: val = Fnum[n](kap, s, w)
        tot += mult(l, n)*val
    return tot

if __name__ == "__main__":
    print("check F_2 against mpmath.quad at kappa=5.3, s=6.25, w=0.15:",
          F2(5.3, 6.25, .15), float(2*mp.pi*mp.quad(lambda r: phi(r, 6.25, .15)*mp.besselj(0, 5.3*r)*r, [5, 6.25, 7.5])))
    print("\n1) Two test points (actual Laplacian):")
    for n, s, w, ref in ((2, 6.5, .15, -71.5269136852074), (3, 6.25, .15, -692.615860491572)):
        v = lhs(n, s, w); print(f"   S^{n} s={s} w={w}: LHS = {float(v):.6f} (trace_test.out {ref}),  V fhat(0) = {float(volS(n)*phi(0, s, w)):.2e}")
    print("\n2) Exact trace formula, S^3 with sqrt(Delta+1) (k = l+1):")
    for s, w in ((6.25, .15), (6.0, .3), (2*np.pi, .15)):
        s_, w_ = mp.mpf(s), mp.mpf(w)
        dphi = lambda r: mp.diff(lambda t: phi(t, s_, w_), r)
        rhs = 2*mp.pi**2*(phi(0, s_, w_) + 2*sum(phi(2*mp.pi*m, s_, w_) + 2*mp.pi*m*dphi(2*mp.pi*m) for m in range(1, 6)))
        print(f"   s={s:.4f} w={w}: spectral side {float(lhs(3, s, w, shifted=True)):.10f}   geometric side {float(rhs):.10f}")
    print("\n3) Scan (numpy, float64; minimum re-evaluated in mpmath): smallest LHS - V fhat(0), s in [4, 8] step 0.01")
    from scipy.special import j0
    Fnp = {n: sp.lambdify((k, S, W), F[n], 'numpy') for n in F}
    def lhs_np(n, s, w, shifted):
        L = int(40/w) + 40; l = np.arange(1, L)
        kap = (l + (n-1)/2) if shifted else np.sqrt(l*(l+n-1.))
        mu = np.array([mult(int(i), n) for i in l], dtype=float)
        if n == 2:
            a, b = max(0., s-14*w), s+14*w; r = (b-a)/2*xg + (a+b)/2
            ph = np.exp(-(r-s)**2/(2*w*w)) + np.exp(-(r+s)**2/(2*w*w))
            val = 2*pi*(b-a)/2*(j0(np.outer(kap, r)) @ (wg*ph*r))
        else: val = Fnp[n](kap, s, w)
        k0 = (n-1)/2 if shifted else 0.
        v0 = float(Fnum[n](mp.mpf(k0), s, w)) if k0 > 0 else float(F0(n, s, w))
        return v0 + np.dot(mu, val)
    for n in (2, 3, 7):
        for shifted in (False, True):
            if n == 2 and shifted: continue
            best = (np.inf, None)
            for w in (.05, .1, .15, .2, .3):
                for s in np.arange(4.0, 8.0001, 0.01):
                    d = lhs_np(n, s, w, shifted) - float(volS(n)*phi(0, s, w))
                    if d < best[0]: best = (d, (round(s, 3), w))
            s0, w0 = best[1]
            chk = float(lhs(n, s0, w0, shifted) - volS(n)*phi(0, s0, w0))
            print(f"   S^{n} {'sqrt(Delta+((n-1)/2)^2)' if shifted else 'Delta'}: min LHS - V fhat(0) = {best[0]:.6e} at (s, w) = {best[1]}  (mpmath: {chk:.6e})", flush=True)
