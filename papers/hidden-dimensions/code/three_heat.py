"""Pure mathematics (spectral geometry, Ric >= 0).
Three-point heat-kernel test (Cheeger-Yau + spectral theorem) on the symmetric Bessel-Neumann law (three_points.py).
Heat kernel of the law: h_t(r) = 1/omega + sum_k exp(-t beta_k^2) F_k(r) / c_k (the Neumann heat kernel of the unit ball
from its centre).  Claims checked:
 H1. h_t(r) >= E_t(r) = (4 pi t)^(-n/2) exp(-r^2/4t) on [0,1] (proof: Duhamel, boundary flux of E_t is outward).
 H2. For nonnegative a_1..a_m on [0,1] the matrices  C = [int a_i(s) a_j(u) E_t(r) dPi],  G = [int a_i a_j h_t dPi]
     satisfy G >= C entrywise, P <= G <= P + exp(-t j^2) (A - P) as matrices (A = Gram, P = mean part):
     the law is feasible for the three-point heat SDP with lambda_1 = j^2.
 H3. The k = 1 coefficient: e1 = int_B E_t F_1 > exp(-t j^2) for small t, so G - C is not diagonal-positive;
     only copositive (a >= 0 is needed)."""
import sys, math, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0] or '.')
from three_points import setup, mu

_cache = {}
def coeffs(S, f, m=4000):
    key = (S['n'], len(S['b']), m)
    if key not in _cache:
        g, gw = np.polynomial.legendre.leggauss(m); r = (g + 1) / 2; wr = gw / 2
        _cache[key] = (r, wr * mu(S, r), S['F'](r))
    r, wmu, Fr = _cache[key]; wgt = wmu * f(r)
    return np.concatenate([[wgt.sum()], Fr @ wgt])          # (int f mu, int f F_k mu)

if __name__ == '__main__':
    for n in [3, 7]:
        S = setup(n, 1500); b, ck, om = S['b'], S['ck'], S['om']; j2 = b[0] ** 2
        print(f"n = {n}, j^2 = {j2:.4f}")
        r = np.linspace(0, 1, 2001); FR = S['F'](r)
        for t in [0.002, 0.005, 0.01, 0.02, 0.05, 0.1, 0.3, 1.0]:
            kk = b ** 2 * t < 60
            h = 1 / om + (np.exp(-t * b[kk] ** 2) / ck[kk]) @ FR[kk]
            E = (4 * math.pi * t) ** (-n / 2) * np.exp(-r * r / (4 * t))
            print(f"   H1 t = {t}: min_r (h_t - E_t)/h_t(0) = {((h - E) / h[0]).min():.2e} ; h_t(1)/E_t(1) = {h[-1] / E[-1]:.3e}", flush=True)
        # H2 with indicator functions and bumps
        rng = np.random.default_rng(3)
        fams = [[(lambda rr, a=a: ((rr >= a) & (rr < a + 0.1)).astype(float)) for a in np.arange(0, 1.0, 0.1)],
                [(lambda rr, c=c, w=w: np.exp(-((rr - c) / w) ** 2)) for c, w in zip(rng.uniform(0, 1, 8), rng.uniform(0.05, 0.4, 8))]]
        for t in [0.003, 0.01, 0.03, 0.1]:
            Et = lambda rr: (4 * math.pi * t) ** (-n / 2) * np.exp(-rr * rr / (4 * t))
            e = coeffs(S, Et)                                     # (e_0, e_k)
            hk = np.exp(-t * b ** 2)
            for fi, fam in enumerate(fams):
                Ahat = np.array([coeffs(S, f) for f in fam])     # m x (K+1)
                wE = np.concatenate([[e[0] / om ** 1], e[1:] / ck])   # C = Ahat diag(e_0/om^2*om?) ...
                # Pi = mu mu mu [1/om + sum F F F / c_k]:  int a_i a_j g dPi = a0_i a0_j g0 / om + sum_k a_ik a_jk g_k / c_k
                C = Ahat[:, :1] @ Ahat[:, :1].T * e[0] / om + (Ahat[:, 1:] * (e[1:] / ck)) @ Ahat[:, 1:].T
                G = Ahat[:, :1] @ Ahat[:, :1].T * 1.0 / om + (Ahat[:, 1:] * (hk / ck)) @ Ahat[:, 1:].T
                A = Ahat[:, :1] @ Ahat[:, :1].T / om + (Ahat[:, 1:] / ck) @ Ahat[:, 1:].T
                P = Ahat[:, :1] @ Ahat[:, :1].T / om
                up = np.linalg.eigvalsh(P + math.exp(-t * j2) * (A - P) - G).min() / np.abs(A).max()
                lo = np.linalg.eigvalsh(G - P).min() / np.abs(A).max()
                ent = ((G - C) / np.abs(G).max()).min()
                print(f"   H2 t = {t}, family {fi} ({len(fam)} functions >= 0): min entry of (G - C)/max|G| = {ent:.2e}; "
                      f"min eig of P + e^(-tj^2)(A-P) - G = {up:.1e}; min eig of G - P = {lo:.1e}")
            print(f"   H3 t = {t}: e_1 - exp(-t j^2) = {e[1] - math.exp(-t * j2):.3e} (int_B E_t F_1 against the eigenvalue factor)", flush=True)
