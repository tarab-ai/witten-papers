"""Pure mathematics. Section 8.1: B^7 = SO(5)/SO(3)_irr.
Method: exact Laurent-polynomial characters of B2 (Weyl numerator divided
by the Weyl denominator in sympy, exact integers), restricted to the torus (2t, t) of SO(3)_irr; Einstein constant by the
Wang-Ziller formula Ric = 1/4 + 1/2 C_chi for -B; volume in closed form; free quotients B^7/Gamma (cyclic bound; the
dihedral group D10 acting on R^5 by rho_2 + 3 sign, which acts freely and fixes no vector)."""
import itertools, math
import sympy as sp
u, v = sp.symbols('u v')          # u = e^{i t1/2}, v = e^{i t2/2}: e^{p e1 + q e2} -> u^(2p) v^(2q)
def signed_perms():
    for perm in itertools.permutations(range(2)):
        psign = 1 if perm == (0, 1) else -1
        for signs in itertools.product((1, -1), repeat=2):
            yield perm, signs, psign * signs[0] * signs[1]
def alt(mu):                       # sum_w sgn(w) e^{w mu}, mu = (m1, m2) half-integers, as Laurent polynomial
    tot = 0
    for perm, signs, sg in signed_perms():
        w = [signs[i] * mu[perm[i]] for i in range(2)]
        tot += sg * u ** int(2 * w[0]) * v ** int(2 * w[1])
    return tot
rho = (sp.Rational(3, 2), sp.Rational(1, 2))
D = alt(rho)
def char(a, b):                    # exact character of the SO(5) module with highest weight a e1 + b e2
    N = alt((a + rho[0], b + rho[1]))
    q = sp.cancel(sp.together(N / D))
    return sp.expand(q)
def dim(a, b): return int(char(a, b).subs({u: 1, v: 1}))
def cas(a, b): return a * (a + 3) + b * (b + 1)          # metric -tr/2 on so(5)
z = sp.symbols('z')
def so3_branch(a, b):              # restrict to SO(3)_irr: torus (2t, t): u = e^{it} = z^2, v = e^{it/2} = z  (z = e^{it/2})
    c = sp.expand(char(a, b).subs({u: z ** 2, v: z}))
    P = sp.Poly(sp.expand(c * z ** 200), z); coeff = {m - 200: int(co) for (m,), co in P.terms()}
    # exponent of z is 2*(weight of SO(3)) ; multiplicity of spin 0 = c[0] - c[2]
    return coeff.get(0, 0) - coeff.get(2, 0)
print('B2 modules (a,b), dim, Casimir (-tr/2), multiplicity of SO(3)_irr-invariants (exact):')
rows = []
for a in range(0, 7):
    for b in range(0, a + 1):
        if a + b == 0: continue
        n = so3_branch(a, b); rows.append((cas(a, b), a, b, dim(a, b), n))
rows.sort()
for r in rows[:14]: print('   Casimir %3d  (%d,%d)  dim %4d  invariants %d' % r)
lam = min(r[0] for r in rows if r[4] > 0)
print('lambda_1 (metric -tr/2) =', lam)
# Einstein constant: -B = 6(-tr/2) for so(5) (B(X,Y) = 3 tr XY). H = SO(3)_irr: -tr(rho(L)^2) = sum m^2 = 10 for spin 2,
# so -B(L,L) = 30. Casimir of h on m (= spin 3, j(j+1) = 12) w.r.t. -B|h: 12/30. Wang-Ziller: Ric = (1/4 + C/2)(-B).
C = sp.Rational(12, 30); E_B = sp.Rational(1, 4) + C / 2
print('Einstein constant for -B:', E_B, '; for -tr/2 (= -B/6):', 6 * E_B, '; lambda_1 for -B:', sp.Rational(lam, 6),
      '; lambda_1/E =', sp.Rational(lam, 1) / (6 * E_B))
# volume for -tr/2: vol SO(5) = vol S^4 vol S^3 vol S^2 vol S^1 ; SO(3)_irr has metric 5 x (standard -tr/2) (sum m^2/2 = 5)
volSO5 = sp.Rational(8, 3) * sp.pi ** 2 * 2 * sp.pi ** 2 * 4 * sp.pi * 2 * sp.pi
volH = 8 * sp.pi ** 2 * sp.Integer(5) ** sp.Rational(3, 2)
V = sp.simplify(volSO5 / volH)
m = sp.sqrt(lam) * V ** sp.Rational(1, 7)
print('vol(B^7) =', V, '=', sp.N(V, 12), ' m = sqrt(16) V^(1/7) =', sp.N(m, 12))
print('the zonal cubic (3,0): invariants', so3_branch(3, 0), ', Casimir', cas(3, 0))
for k in (2, 3, 5):
    print(f'  cyclic bound |Gamma| = {k}: sqrt(18) (V/{k})^(1/7) = {float(sp.sqrt(18) * (V / k) ** sp.Rational(1, 7)):.6f}')
# ---- free quotients: an element of SO(5) with angles (al, be) is conjugate into SO(3)_irr iff {+-al,+-be} = {+-2t,+-t} mod 2pi
def conj_into_H(al, be, tol=1e-9):
    def eq(x, y): return abs((x - y + math.pi) % (2 * math.pi) - math.pi) < tol
    for t in [2 * math.pi * k / 7200 for k in range(7200)]:
        for (p, q) in ((al, be), (be, al)):
            if (eq(p, 2 * t) or eq(p, -2 * t)) and (eq(q, t) or eq(q, -t)): return True
    return False
def chi_num(a, b, al, be):          # character value at angles (al, be), by evaluating the exact Laurent polynomial
    c = char(a, b); return complex(c.subs({u: sp.exp(sp.I * al / 2), v: sp.exp(sp.I * be / 2)}).evalf())
print('\nD10 acting on R^5 = rho_2 (rotation by 2pi/5 in a plane, reflection) + 3 sign:')
# classes: 1; r^{+-1} (angles (2pi/5, 0)), r^{+-2} (angles (4pi/5, 0)); 5 reflections s: eigenvalues (1,-1 | -1,-1,-1) -> angles (pi, pi)
classes = [((0.0, 0.0), 1), ((2 * math.pi / 5, 0.0), 2), ((4 * math.pi / 5, 0.0), 2), ((math.pi, math.pi), 5)]
print('  free (no non-identity element conjugate into SO(3)_irr):', not any(conj_into_H(al, be) for (al, be), _ in classes[1:]))
print('  fixed vectors on R^5:', round(sum(n * chi_num(1, 0, al, be).real for (al, be), n in classes) / 10, 6))
best = None
for r in rows:
    if r[4] == 0: continue
    c, a, b = r[0], r[1], r[2]
    inv = sum(n * chi_num(a, b, al, be) for (al, be), n in classes) / 10
    print(f'  module ({a},{b}) Casimir {c}: dim of D10-invariants {inv.real:.6f}')
    if inv.real > .5: best = c; break
print(f'  lambda_1(B^7/D10) = {best}, m = {float(sp.sqrt(best) * (V / 10) ** sp.Rational(1, 7)):.6f}')
print('\nZ2 generated by the free involution with angles (pi, pi):', 'free' if not conj_into_H(math.pi, math.pi) else 'not free')
for r in rows:
    if r[4] == 0: continue
    c, a, b = r[0], r[1], r[2]
    inv = (chi_num(a, b, 0, 0) + chi_num(a, b, math.pi, math.pi)) / 2
    if inv.real > .5:
        print(f'  first module with invariants: ({a},{b}) Casimir {c}; m(B^7/Z2) = {float(sp.sqrt(c) * (V / 2) ** sp.Rational(1, 7)):.6f}'); break
