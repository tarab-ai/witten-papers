# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# Second route to v, p and the large-field form for the cone on CP^3 (nothing taken from moduli_metric.py or cones.py).
# The closed three-form is written in coordinates (x in R^4 = chart of S^4, y in R^3 = fibre); metric, closure and co-closure are computed from it.
import numpy as np, itertools, mpmath as mp
from itertools import permutations, combinations
pi = np.pi
eta = np.zeros((3,4,4))                                        # 't Hooft symbols
for i in range(3):
    for a in range(3):
        for b in range(3): eta[i,a,b] = np.linalg.det(np.eye(3)[[i,a,b]])
    eta[i,i,3] = 1; eta[i,3,i] = -1
def sign(p): return round(np.linalg.det(np.eye(len(p))[list(p)]))
def wedge(a, b):                                               # antisymmetric component arrays
    p, q = a.ndim, b.ndim; t = np.multiply.outer(a, b); out = np.zeros_like(t)
    for c in combinations(range(p+q), p):
        rest = [k for k in range(p+q) if k not in c]; out += sign(list(c)+rest)*np.transpose(t, np.argsort(list(c)+rest))
    return out
def phi(X, sgn=1):                                             # r0 = 1: alpha^2 = (1+rho^2)^(-1/2)/4, beta^2 = (1+rho^2)^(1/2)/2
    x, y = X[:4], X[4:]; f = 1/(1+x@x); rho2 = y@y; al = .5*(1+rho2)**-.25; be2 = .5*(1+rho2)**.5
    A = np.zeros((3,7)); A[:,:4] = -2*f*np.einsum('iab,a->ib', eta, x)                        # instanton = connection on the bundle of two-forms
    Dy = np.zeros((3,7)); Dy[:,4:] = np.eye(3)
    for i, j, k in permutations(range(3)): Dy[i] += sign((i,j,k))*A[j]*y[k]
    F = np.zeros((3,7,7)); F[:,:4,:4] = -4*f*f*eta             # F = dA + (1/2) eps A A, checked below
    ph = al**3*wedge(wedge(Dy[0], Dy[1]), Dy[2])
    for i in range(3): ph = ph+sgn*al*be2*wedge(Dy[i], F[i])
    return ph, A, F
def metric(ph):                                                # 6 g_ij vol = i_i phi ^ i_j phi ^ phi
    B = np.zeros((7,7)); top = tuple(range(7))
    for i in range(7):
        w = wedge(ph[i], ph)
        for j in range(i, 7): B[i,j] = B[j,i] = wedge(w, ph[j])[top]/6
    d = np.linalg.det(B); return B/np.sign(d)/abs(d)**(1/9)
eps7 = {p: sign(p) for p in permutations(range(7))}
def star3(ph, g):
    gi = np.linalg.inv(g); up = np.einsum('abc,ai,bj,ck->ijk', ph, gi, gi, gi); out = np.zeros((7,)*4); s = np.sqrt(np.linalg.det(g))
    for p, e in eps7.items(): out[p[3:]] += e*up[p[:3]]/6*s
    return out
def dform(fun, X, h=2e-4):                                     # exterior derivative, central differences of 4th order
    n = fun(X).ndim; D = []
    for k in range(7):
        e = np.eye(7)[k]*h; D.append((8*(fun(X+e)-fun(X-e))-(fun(X+2*e)-fun(X-2*e)))/(12*h))
    D = np.array(D); out = np.zeros_like(D)
    for k in range(n+1): out += (-1)**k*np.moveaxis(D, 0, k)
    return out
rng = np.random.default_rng(3); X = np.r_[rng.normal(size=4)*.6, rng.normal(size=3)*.8]
Af = lambda Z: np.array([phi(Z)[1][i] for i in range(3)])
ph0, A, F = phi(X); dA = np.array([dform(lambda Z, i=i: phi(Z)[1][i], X) for i in range(3)])
FF = dA+np.array([wedge(A[1],A[2]), wedge(A[2],A[0]), wedge(A[0],A[1])])
print("curvature of the connection equals the form used: max difference %.1e" % abs(FF-F).max())
for s in (1, -1):
    f3 = lambda Z: phi(Z, s)[0]; g = metric(f3(X)); G4 = lambda Z: star3(f3(Z), metric(f3(Z)))
    print("sign %+d: |d phi| = %.1e, |d * phi| = %.1e, metric positive: %s" % (s, abs(dform(f3, X)).max(), abs(dform(G4, X)).max(), bool((np.linalg.eigvalsh(g) > 0).all())))
    if abs(dform(f3, X)).max() < 1e-6: good = s
g = metric(phi(X, good)[0]); y = X[4:]; x = X[:4]; f = 1/(1+x@x); rho2 = y@y
Dy = np.zeros((3,7)); Dy[:,4:] = np.eye(3)
for i, j, k in permutations(range(3)): Dy[i] += sign((i,j,k))*A[j]*y[k]
gg = .25*(1+rho2)**-.5*Dy.T@Dy; gg[:4,:4] += .5*(1+rho2)**.5*4*f*f*np.eye(4)
print("metric from phi = (1/4)(1+rho^2)^(-1/2)|Dy|^2 + (1/2)(1+rho^2)^(1/2) h(S^4): max difference %.1e" % abs(g-gg).max())
# curvature check of the normalisation at infinity: r = (1+rho^2)^(1/4), dr^2/(1-r^-4) = (1/4)(1+rho^2)^(-1/2) drho^2
mp.mp.dps = 25
v = 2*mp.pi**2/3; v2 = mp.quad(lambda s: 2*mp.pi**2*s**3*16/(1+s*s)**4/4, [0, 1, mp.inf])
L = mp.mpf(10)**6; per = lambda Rr: mp.pi/2*mp.quad(lambda s: s*s*(1+s*s)**(-mp.mpf(3)/4), [0,1,10,100,1000,10**4,10**5,Rr])-mp.pi/3*(1+Rr**2)**(mp.mpf(3)/4)
print("v = volume of the zero section = %s (2 pi^2/3 = %s)" % (mp.nstr(v2, 12), mp.nstr(v, 12)))
p1, p2 = -per(L/16), -per(L); p = (4*p2-p1)/3      # the remainder falls like 1/r
print("p = -finite part of int phi over the fibre = %s (result.md: 2.7458)" % mp.nstr(p, 8))
print("== large-field form from the volume: K = -(3/kappa^2) V_reg, V_reg = finite part of the volume of X")
# volume element alpha^3 beta^4 d^3y * 8 pi^2/3
Vf = lambda Rr: (8*mp.pi**2/3)*(mp.pi/8)*mp.quad(lambda s: s*s*(1+s*s)**(mp.mpf(1)/4), [0,1,10,100,1000,Rr])
R = mp.mpf(3000); r = (1+R*R)**(mp.mpf(1)/4); cone = (2*mp.pi**3/3)*(r**7/7-r**3/6)
fin = Vf(R)-cone; fin2 = Vf(4*R)-(2*mp.pi**3/3)*((1+16*R*R)**(mp.mpf(7)/4)/7-(1+16*R*R)**(mp.mpf(3)/4)/6)
# next term of the expansion is ~ 1/r: extrapolate
q = (1+R*R)**(mp.mpf(1)/4)/(1+16*R*R)**(mp.mpf(1)/4); Vreg = (fin2-q*fin)/(1-q)
Vg = (2*mp.pi**3/3)*mp.beta(-mp.mpf(7)/4, mp.mpf(3)/2)/4
print("  V_reg/r0^7: numerically %s, closed form %s ; -v p/7 = %s" % (mp.nstr(Vreg, 9), mp.nstr(Vg, 12), mp.nstr(-v*(-mp.pi/4*mp.beta(-mp.mpf(3)/4, mp.mpf(3)/2))/7, 12)))
# M11 = 1. Constants by reduction to type IIA with g_s = a' = 1: 2 kappa^2 = 2 pi R11 * (2pi)^7, T_M2 = (1/(2pi))/(2 pi R11), R11 = 1
k2 = 2*mp.pi*(2*mp.pi)**7/2; T = 1/(2*mp.pi)/(2*mp.pi)
K = lambda x: -3/k2*Vg*(x/(2*T*p))**(mp.mpf(7)/3)              # r0^3 = x/(2 T p)
mu = lambda x: mp.diff(K, x); ph = lambda x: mp.diff(K, x, 2)
xs = mp.findroot(lambda x: mp.diff(lambda z: (mu(z)-ph(z))/mu(z)**2, x), 2.3); Cl = (mu(xs)-ph(xs))/mu(xs)**2/2/(8*mp.pi**3)
print("  best x = %s, r0 = %s, bound C >= %s (result.md: 0.1881 at r0 = 2.56)" % (mp.nstr(xs, 8), mp.nstr((xs/(2*T*p))**(mp.mpf(1)/3), 5), mp.nstr(Cl, 6)))
