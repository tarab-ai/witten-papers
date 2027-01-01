"""Pure mathematics (spectral geometry, Ric >= 0).
Checks for Theorem 5.1:
 1. the glued ball X_n (flat ball B_1, boundary points z ~ -z): radial gap and true lambda_1;
 2. the smooth family M_eps = (boundary of a rounded flat disc in R^{n+1}) / (-1), sec >= 0:
    gap of functions of d(p,.) times V^{2/n} -> j^2 omega^{2/n} (one-centre no-go);
 3. hypersurface bound m <= 2 pi |Sigma| / V^{(n-1)/n} on round spheres (equator) and flat tori."""
import math, numpy as np
from scipy.special import jv, jvp, gamma
from scipy.optimize import brentq
from scipy.linalg import eigh_tridiagonal
from scipy.sparse import diags
from scipy.sparse.linalg import eigsh

om = lambda n: math.pi ** (n / 2) / gamma(n / 2 + 1)
area_sphere = lambda k: 2 * math.pi ** ((k + 1) / 2) / gamma((k + 1) / 2)   # |S^k|

def first_root(f, lo=1e-6, hi=40.0, N=40000):
    x = np.linspace(lo, hi, N); y = f(x)
    i = np.where(np.sign(y[:-1]) * np.sign(y[1:]) < 0)[0][0]
    return brentq(f, x[i], x[i + 1], xtol=1e-14)

def neumann(n, l):      # first positive root of x J_mu'(x) = (n/2-1) J_mu(x), mu = l + n/2 - 1
    mu = l + n / 2 - 1
    f = lambda x: x * jvp(mu, x) - (n / 2 - 1) * jv(mu, x)
    lo = 1e-3 if l > 0 else 0.5          # l = 0: skip the trivial root at 0
    return first_root(f, lo)

def dirichlet(n, l):
    return first_root(lambda x: jv(l + n / 2 - 1, x), 0.5)

def rim_family(n, eps, N=20000):
    """weight A(s) = rho(s)^{n-1}, rho = s on [0,a], a = 1 - eps, then a quarter circle of radius eps."""
    a = 1 - eps; L = a + math.pi * eps / 2
    s = np.linspace(0, L, N + 1); h = s[1] - s[0]
    mid = 0.5 * (s[:-1] + s[1:])
    rho = np.where(mid <= a, mid, a + eps * np.sin((mid - a) / max(eps, 1e-300)))
    w = rho ** (n - 1)                                   # weight on each element
    # P1 elements: stiffness and lumped mass
    K_main = np.zeros(N + 1); K_main[:-1] += w / h; K_main[1:] += w / h
    K_off = -w / h
    Mlump = np.zeros(N + 1); Mlump[:-1] += w * h / 2; Mlump[1:] += w * h / 2
    d = 1 / np.sqrt(Mlump)
    # symmetric tridiagonal D K D
    lam = eigh_tridiagonal(K_main * d * d, K_off * d[:-1] * d[1:], select='i', select_range=(0, 1), eigvals_only=True)
    V = n * om(n) * np.sum(w * h)
    return lam[1], V

if __name__ == '__main__':
    for n in [2, 3, 7, 8]:
        j = dirichlet(n, 1)                  # = j_{n/2,1} (l = 1 Dirichlet) = radial Neumann root
        j0 = neumann(n, 0)
        bound = j * om(n) ** (1 / n)
        print(f"n = {n}: j_(n/2) = {j:.6f} (radial Neumann root {j0:.6f}); one-point bound m* = {bound:.4f}")
        roots = []
        for l in range(0, 7):
            x = neumann(n, l) if l % 2 == 0 else dirichlet(n, l)
            roots.append((x, l))
        roots.sort()
        x1, l1 = roots[0]
        print(f"   glued ball X: lowest modes (root, l): " + ", ".join(f"({x:.4f}, {l})" for x, l in roots[:4]))
        print(f"   lambda_1(X) = {x1**2:.4f} from l = {l1};  m(X) = {x1 * om(n)**(1/n):.4f};  radial gap gives {j0 * om(n)**(1/n):.4f}")
        for eps in [0.2, 0.1, 0.05, 0.02, 0.01]:
            lam, V = rim_family(n, eps)
            print(f"   M_eps, eps = {eps:5.2f}: radial gap * V^(2/n) = {lam * V**(2/n):9.4f}  -> sqrt = {math.sqrt(lam) * V**(1/n):.4f}  (limit {bound:.4f}); V/omega = {V/om(n):.4f}")
        sph = 2 * math.pi * area_sphere(n - 1) / area_sphere(n) ** ((n - 1) / n)
        print(f"   hypersurface bound on round S^{n} (equator, least area): {sph:.4f}  vs  m(S^{n}) = {math.sqrt(n) * area_sphere(n)**(1/n):.4f}")
    # 4. hypersurface bound on the glued ball X (and on M_eps as eps -> 0): Sigma = equatorial disc {x_1 = 0},
    #    totally geodesic, area omega_{n-1} R^{n-1}, V = omega_n R^n
    for n in [2, 3, 7, 8]:
        print(f"n = {n}: hypersurface bound on X with the equatorial disc: 2 pi omega_(n-1)/omega_n^((n-1)/n) = {2*math.pi*om(n-1)/om(n)**((n-1)/n):.4f}")
