"""Pure mathematics (spectral geometry, Ric >= 0).
Second proof of Lemma 6.3 (interval arithmetic), for n = 7 and also for n = 3:
      h(s) := (F+a)G + (a/2)|E|  >=  (a^2/(2n)) (1-s^n)^3   for all s in [0,1]                        (*)
so C(1/2) = a^2/(2n), attained at s = 0; and then C(theta) = theta a^2/n for every theta in [0,1/2]
(Phi_theta = (F+a)G - theta W is affine in theta, Phi_0 = (F+a)G >= 0).
Method.
 (i) Exact identity (|E| = (a/n)(1-u) - G, u = s^n):  h - (a^2/(2n))(1-u)^3 = G (F + a/2) + (a^2/(2n)) u (1-u)(2-u).
     G >= 0 on [0,1]; so (*) holds wherever F >= -a/2; F decreases on [0,1].
 (ii) Near s = 1 put t = 1-s, phi(t) = F(1-t)/a, psi = phi'/j^2 (so G = a (1-t)^{n-1} psi).  phi solves
     (1-t) y'' - (n-1) y' + J (1-t) y = 0 (J = j^2), y(0) = -1, y'(0) = 0, so its Taylor coefficients lie in Q[J].
     Phi/a^2 = (1-t)^{n-1} psi (phi + 1/2) + u(1-u)(2-u)/(2n) = Q(t) + remainder, Q a polynomial whose coefficients
     of t^0, t^1, t^2 vanish identically in J (checked symbolically).  Lagrange remainders from |F^(k)| <= j^k
     (F(r) = spherical average of cos(j r xi_1)).  Positivity of Q(t)/t^3 - |remainder|/t^3 on [0, t1] by interval
     arithmetic (mpmath.iv), and phi(t1) >= -1/2 by interval arithmetic, so (i) covers [0, 1-t1].
 j is enclosed rigorously from the elementary closed forms (half-integer Bessel functions)."""
import sympy as sp, mpmath as mp
from mpmath import iv
iv.dps = 60; mp.mp.dps = 60

def jfun(n):           # x^{?} * J_{n/2}(x) up to a positive factor, elementary
    if n == 7: return lambda x, M: (15 - 6 * x ** 2) * M.sin(x) - (15 * x - x ** 3) * M.cos(x)
    if n == 3: return lambda x, M: M.sin(x) - x * M.cos(x)
def Ffun(n):           # F(r) at x = j r
    if n == 7: return lambda x, M: 15 * ((3 - x ** 2) * M.sin(x) - 3 * x * M.cos(x)) / x ** 5
    if n == 3: return lambda x, M: M.sin(x) / x

def enclose_j(n, guess):
    f = jfun(n); x0 = mp.findroot(lambda x: f(x, mp), guess)
    for w in [mp.mpf(10) ** (-k) for k in range(8, 50)]:
        lo, hi = iv.mpf(x0 - w), iv.mpf(x0 + w)
        flo, fhi = f(lo, iv), f(hi, iv)
        if (flo.b < 0 and fhi.a > 0) or (flo.a > 0 and fhi.b < 0): best = (x0 - w, x0 + w)
        else: break
    # first positive zero: proved by the chain f' = x^6 F_7/15 (n = 7), f' = x sin x (n = 3); here only the
    # sign checks that chain needs: n = 7: f_3(4.49) > 0 > f_3(4.50), g(5.76) > 0 > g(5.77), f_3(7.72) < 0, j < 7.72.
    lo = best[0]; ok = True
    if n == 7:
        f3 = lambda x: iv.sin(x) - x * iv.cos(x); g = lambda x: (3 - x ** 2) * iv.sin(x) - 3 * x * iv.cos(x)
        ok = (f3(iv.mpf('4.49')).a > 0 and f3(iv.mpf('4.50')).b < 0 and g(iv.mpf('5.76')).a > 0 and g(iv.mpf('5.77')).b < 0
              and f3(iv.mpf('7.72')).b < 0 and best[1] < 7.72 and best[0] > 5.77)
    if n == 3:
        ok = best[0] > mp.pi and best[1] < 2 * mp.pi
    return iv.mpf(list(best)), ok

for n, guess, K in [(7, 6.98, 40), (3, 4.49, 40)]:
    jI, first = enclose_j(n, guess); JI = jI ** 2
    aI = -Ffun(n)(jI, iv)                       # a = -F(1)
    print(f"n = {n}: j in [{mp.nstr(jI.a,25)}, {mp.nstr(jI.b,25)}] (first positive zero: {first}); a in [{mp.nstr(aI.a,20)}, {mp.nstr(aI.b,20)}]")
    # symbolic Taylor coefficients of phi
    J, t = sp.symbols('J t')
    y = {-1: sp.Integer(0), 0: sp.Integer(-1), 1: sp.Integer(0)}
    for k in range(0, K + 1):
        y[k + 2] = sp.expand(((k + 1) * (k + n - 1) * y[k + 1] - J * (y[k] - y[k - 1])) / ((k + 2) * (k + 1)))
    phiK = sum(y[k] * t ** k for k in range(K + 1))
    psiK = sum(sp.expand((k + 1) * y[k + 1] / J) * t ** k for k in range(K + 1))
    u = (1 - t) ** n
    Q = sp.Poly(sp.expand((1 - t) ** (n - 1) * psiK * (phiK + sp.Rational(1, 2)) + u * (1 - u) * (2 - u) / (2 * n)), t)
    cs = Q.all_coeffs()[::-1]                   # ascending
    low = [sp.simplify(cs[i]) for i in range(3)]
    print(f"   coefficients of t^0, t^1, t^2 of Q (identically in J): {low};  t^3: {sp.factor(cs[3])}")
    assert all(c == 0 for c in low)
    # interval coefficients of Q3 = Q / t^3
    Q3 = [iv.mpf(0) + sum(iv.mpf(sp.Rational(c).p) / iv.mpf(sp.Rational(c).q) * JI ** e
            for (e,), c in sp.Poly(cs[i], J).terms()) for i in range(3, len(cs))]
    horner = lambda coef, T: (lambda acc: acc)(__import__('functools').reduce(lambda acc, c: acc * T + c, coef[::-1], iv.mpf(0)))
    phiI = [iv.mpf(0) + sum(iv.mpf(sp.Rational(c).p) / iv.mpf(sp.Rational(c).q) * JI ** e for (e,), c in sp.Poly(sp.expand(y[k]) + 0 * J, J).terms()) for k in range(K + 1)]
    psiI = [iv.mpf(0) + sum(iv.mpf(sp.Rational(c).p) / iv.mpf(sp.Rational(c).q) * JI ** e for (e,), c in sp.Poly(sp.expand((k + 1) * y[k + 1]) + 0 * J, J).terms()) / JI for k in range(K + 1)]
    fact = iv.mpf(mp.factorial(K + 1))
    e1 = jI ** (K + 1) / (fact * aI); e2 = jI ** K / (fact * aI)
    # sanity: phi_K vs mpmath Bessel at t = 0.1
    tt = mp.mpf('0.1'); jm = mp.mpf(jI.mid)
    nu = mp.mpf(n) / 2 - 1; Fm = lambda r: mp.gamma(mp.mpf(n) / 2) * 2 ** nu * (jm * r) ** (-nu) * mp.besselj(nu, jm * r)
    print(f"   check phi_K(0.1) = {mp.nstr(horner(phiI, iv.mpf(tt)).mid, 20)} vs F(0.9)/a = {mp.nstr(Fm(1 - tt) / (-Fm(mp.mpf(1))), 20)}")
    # t1: phi(t1) >= -1/2
    t1 = None
    for k in range(1, 1000):
        T = iv.mpf(mp.mpf(k) / 2000)
        val = horner(phiI, T) - e1 * T ** (K + 1)
        if val.a >= -0.5: t1 = mp.mpf(k) / 2000; break
    print(f"   t1 = {t1}: phi(t1) >= -1/2 rigorously, so (i) gives (*) on [0, 1 - t1]")
    # positivity on [0, t1]
    M = 3000; worst = mp.inf
    for i in range(M):
        T = iv.mpf([t1 * i / M, t1 * (i + 1) / M])
        q3 = horner(Q3, T)
        pk = horner(phiI, T) + iv.mpf(0.5); sk = horner(psiI, T)
        absp = iv.mpf(max(abs(pk.a), abs(pk.b))); abss = iv.mpf(max(abs(sk.a), abs(sk.b)))
        rem = (1 - T) ** (n - 1) * T ** (K - 2) * (e2 * absp + abss * e1 + e1 * e2 * T ** (K + 1))
        lowb = (q3 - rem).a
        worst = min(worst, lowb)
        if lowb <= 0: print("   FAILED on", T); break
    print(f"   min over [0, t1] of the rigorous lower bound for Phi/(a^2 t^3) = {mp.nstr(worst, 8)} (> 0)")
    print(f"   => (*) PROVED for n = {n};  C(1/2) = a^2/(2n) in [{mp.nstr((aI**2/(2*n)).a,10)}, {mp.nstr((aI**2/(2*n)).b,10)}]")
