"""Pure mathematics. Section 8.1: round spherical space forms S^7/Gamma, explicit members of the
known list (Wolf; Allcock arXiv:1509.00906, Thm 1.1). Each group below is written down by hand.
Method: build the complex representation as an induced (monomial) representation, realify it to
R^8, and count invariant harmonics of degree k with the O(8) generating function sum_k chi_{H_k}(g) t^k = (1-t^2)/det(1-t g).
Checks per group: order, freeness, complex irreducibility, Frobenius-Schur indicator (R-irreducible iff FS != +1),
first k with invariant harmonics, lambda_1 = k(k+6), m = sqrt(lambda_1) (pi^4/(3|G|))^(1/7)."""
import numpy as np, math, itertools
pi = math.pi
def close(gens):
    G = [np.eye(gens[0].shape[0], dtype=complex)]; seen = {tuple(np.round(G[0], 7).ravel())}; i = 0
    while i < len(G):
        for g in gens:
            h = G[i] @ g; k = tuple(np.round(h, 7).ravel())
            if k not in seen: seen.add(k); G.append(h)
        i += 1
        if len(G) > 5000: raise RuntimeError('too big')
    return G
def realify(g):
    return np.block([[g.real, -g.imag], [g.imag, g.real]])
def harmonic_counts(G, K=8):
    tot = np.zeros(K + 1)
    for g in G:
        R = realify(g); ev = np.linalg.eigvals(R)
        c = np.zeros(K + 1, complex); c[0] = 1
        for e in ev:
            for p in range(1, K + 1): c[p] += e * c[p - 1]
        h = c.copy(); h[2:] -= c[:-2]
        tot += h.real
    return np.round(tot / len(G), 6)
def report(name, G):
    n = len(G)
    free = min(min(abs(e - 1) for e in np.linalg.eigvals(g)) for g in G if not np.allclose(g, np.eye(4)))
    chi = np.array([np.trace(g) for g in G]); norm = (abs(chi) ** 2).mean().real
    fs = np.mean([np.trace(g @ g) for g in G]).real
    H = harmonic_counts(G); k = next(i for i in range(1, len(H)) if H[i] > .5)
    lam = k * (k + 6); m = math.sqrt(lam) * (pi ** 4 / 3 / n) ** (1 / 7)
    print(f'{name:38s} |G|={n:4d} free={free > 1e-9} <chi,chi>={norm:.3f} FS={fs:+.3f} '
          f'invariant harmonics k=1..8: {[int(x) for x in H[1:]]}  lambda1={lam}  m={m:.6f}')
    return lam, m
def zeta(n, k=1): return np.exp(2j * pi * k / n)
def induced_cyclic(m_, rpow, T, eps):
    """Z_m : Z_T with B A B^-1 = A^rpow, B acting on A through order d = ord(rpow); rep induced from <A, B^d> with
    A -> zeta_m, B^d -> eps (a root of unity). Returns generators (A, B) as d x d monomial matrices."""
    d = 1; x = rpow % m_
    while x != 1: x = x * rpow % m_; d += 1
    A = np.diag([zeta(m_) ** (pow(rpow, -i, m_) if False else pow(rpow, i, m_)) for i in range(d)])
    B = np.zeros((d, d), complex)
    for i in range(d - 1): B[i + 1, i] = 1
    B[0, d - 1] = eps
    return A, B
print('--- type I, A = Z5, T = Z8 (the group G40 of section 2A), induced from <A,B^4> = Z10, B^4 -> -1')
A, B = induced_cyclic(5, 2, 8, -1)
assert np.allclose(B @ A @ np.linalg.inv(B), np.linalg.matrix_power(A, 2)) or np.allclose(B @ A @ np.linalg.inv(B), np.linalg.matrix_power(A, 3))
G40 = close([A, B]); report('Z5:Z8 (G40)', G40)
A2, B2 = induced_cyclic(5, 2, 8, 1); Gb = close([A2, B2])
print('   same group with B^4 -> +1 (the other degree-4 irreducible): order', len(Gb), ', free =',
      all(min(abs(e - 1) for e in np.linalg.eigvals(g)) > 1e-9 for g in Gb if not np.allclose(g, np.eye(4))))
print('--- type I, A = Z5, T = Z16 ; A = Z13, T = Z8 (r = 5, order 4 mod 13)')
A, B = induced_cyclic(5, 2, 16, zeta(16, 4) * 0 + zeta(4)); report('Z5:Z16', close([A, B]))
A, B = induced_cyclic(13, 5, 8, -1); report('Z13:Z8', close([A, B]))
print('--- type II, A = Z3, T = Q16, the index-2 subgroup Q8 of T centralising A (Allcock type II, |A| = 3)')
# Q16 = <x, y | x^8 = 1, y^2 = x^4, y x y^-1 = x^-1>; T1 = <x^2, y> = Q8 centralises A; x inverts A.
# rep: induced from A x T1 of chi (x) sigma, sigma = 2-dim rep of Q8: x^2 -> diag(i,-i), y -> [[0,-1],[1,0]]
w = zeta(3); I2 = np.eye(2)
sx2 = np.diag([1j, -1j]); sy = np.array([[0, -1], [1, 0]], complex)
# coset reps {1, x}; x^2 in T1; x a x^-1 = a^-1, x y x^-1 = x^2 y (since y x^-1 = x y => x y x^-1 = x^2 y)
Z = np.zeros((2, 2), complex)
def blk(P, Q, R, S): return np.block([[P, Q], [R, S]])
Aop = blk(w * I2, Z, Z, w.conjugate() * I2)              # a acts by chi on coset 1, by chi(x^-1 a x) = chi(a^-1) on coset x
Yop = blk(sy, Z, Z, sx2 @ sy)                            # y: on coset x acts by sigma(x^-1 y x) = sigma(x^-2 ... ) -> use x^-1 y x = x^-2 y
Yop = blk(sy, Z, Z, np.linalg.inv(sx2) @ sy)
Xop = blk(Z, sx2, I2, Z)                                 # x: e_1 -> e_x, e_x -> x^2 e_1
Gq = close([Aop, Yop, Xop])
xx = Xop; print('   relations: x^8=1', np.allclose(np.linalg.matrix_power(xx, 8), np.eye(4)), ' y^2=x^4', np.allclose(Yop @ Yop, np.linalg.matrix_power(xx, 4)),
               ' yxy^-1=x^-1', np.allclose(Yop @ xx @ np.linalg.inv(Yop), np.linalg.inv(xx)), ' xax^-1=a^-1', np.allclose(xx @ Aop @ np.linalg.inv(xx), np.linalg.inv(Aop)),
               ' ya=ay', np.allclose(Yop @ Aop, Aop @ Yop))
report('Z3:Q16 (type II, order 48)', Gq)
print('--- type II, A = Z15, T = Q8 acting on A through Q8/Z4 x ... = Z2 x Z2 (i -> inversion on Z3, j -> inversion on Z5)')
# Q8 = <i, j>, i acts on Z15 by r1 (= -1 mod 3, +1 mod 5) -> 4 mod 15 ... r1 = 11 (11 = -1 mod 3, 1 mod 5); j by r2 = 4 (4 = 1 mod 3, -1 mod 5)
# rep: induced from A x <-1> (index 4) of chi_15 (x) (-1 -> -1)
rset = [1, 11, 4, 44 % 15]                               # coset reps 1, i, j, ij acting by these automorphisms
Aop = np.diag([zeta(15) ** r for r in rset])
# realise Q8 acting on the 4 cosets: use the regular action of Q8/{+-1} = Z2xZ2 with a 2-cocycle; simplest: build as matrices
qi = np.array([[1j, 0], [0, -1j]]); qj = np.array([[0, -1], [1, 0]], complex)
# induced rep = Ind_{A x {+-1}}^{G} (chi (x) sign): equivalently chi-twisted tensor: G acts on C^4 = span of cosets
# construct as: e_c -> for t in Q8, t e_c = e_{tc} * (cocycle); we use the faithful 2-dim rep of Q8 tensored appropriately:
# W = Ind = (C^2 of Q8) (x) (permutation-like twist on A). Since A x {+-1} is normal with quotient Z2xZ2, use:
I = np.diag([1, 1j, 1, 1j])  # placeholder (replaced below)
# direct construction: basis e_{c}, c in {1,i,j,k} of Q8/{+-1}; choose section s(c) in Q8; t s(c) = +-1 * s(c') -> sign
quat = {'1': np.eye(2, dtype=complex), 'i': qi, 'j': qj, 'k': qi @ qj}
names = ['1', 'i', 'j', 'k']; aut = {'1': 1, 'i': 11, 'j': 4, 'k': 44 % 15}
def lab(M):
    for nme in names:
        for s in (1, -1):
            if np.allclose(M, s * quat[nme]): return nme, s
def tmat(t):
    M = np.zeros((4, 4), complex)
    for c, nm in enumerate(names):
        nm2, s = lab(quat[t] @ quat[nm]); M[names.index(nm2), c] = s     # sign -1 = image of the involution, acts by -1
    return M
Aop = np.diag([zeta(15) ** pow(aut[nm], 1, 15) for nm in names])
# check: s(c)^-1 a s(c) = a^{aut c}? chi applied to s(c)^-1 a s(c): use automorphism inverse = itself (involutions)
G120 = close([Aop, tmat('i'), tmat('j')])
iop, jop = tmat('i'), tmat('j')
print('   relations: i a i^-1 = a^11', np.allclose(iop @ Aop @ np.linalg.inv(iop), np.linalg.matrix_power(Aop, 11)),
      ' j a j^-1 = a^4', np.allclose(jop @ Aop @ np.linalg.inv(jop), np.linalg.matrix_power(Aop, 4)), ' i^2 = j^2', np.allclose(iop @ iop, jop @ jop))
report('Z15:Q8 (type II, I_T = Z2xZ2)', G120)
print('--- 2O (type IV, order 48): its only 4-dimensional irreducible representation (spin 3/2) is not free')
# spin-3/2 eigenvalues of an SU(2) element with eigenvalues e^{+-i th}: e^{+-3i th}, e^{+-i th}; elements of order 3: th = 2pi/3
th = 2 * pi / 3; print('   eigenvalues at an element of order 3:', np.round(np.exp(1j * np.array([3, 1, -1, -3]) * th), 6))
print('--- reducible example for comparison: RP^7 =', 4 * (pi ** 4 / 6) ** (1 / 7))
print('--- bound of section 2A: sqrt(40)(pi^4/120)^(1/7) =', math.sqrt(40) * (pi ** 4 / 120) ** (1 / 7),
      ';  bound with |G| >= 17:', math.sqrt(40) * (pi ** 4 / 51) ** (1 / 7))
