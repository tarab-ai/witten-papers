"""Theoretical particle physics (proton decay in unified theories); nothing here concerns cryptography.

Proton decay by exchange of heavy gauge bosons (dimension six): ordinary SU(5)/SO(10) in four dimensions
against M-theory on G2 manifolds with SU(5) on Q = S^3/Z_n (Friedmann-Witten hep-th/0211269,
Klebanov-Witten hep-th/0304079, model of hep-ph/0201018).
In four dimensions every vertex pair gets 1/M^2. On Q it gets V_Q F(P,P'), F the Green function of the
Laplacian on sections with holonomy exp(2 pi i Qw) (the X boson); at P = P' it is cut off: F_loc."""
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(1)
pi = np.pi
print("== A. Green function on S^3/Z_n (radius 1), X boson with holonomy exp(2 pi i r/n)")
def G3(c):                      # Green function on S^3 up to a constant (drops out: sum of phases = 0)
    c = np.clip(c, -1, 1); x = np.arccos(c); s = np.sqrt(1 - c*c)
    with np.errstate(divide='ignore', invalid='ignore'):
        v = (pi - x) * c / s
    return np.where(x > pi - 1e-7, -1., v) / (4*pi**2)
def G(z, w, n, r):              # z, w: arrays (N,2) of unit vectors in C^2; gamma = exp(2 pi i/n)
    t = 0
    for k in range(n):
        t = t + np.exp(2j*pi*r*k/n) * G3(np.real(np.sum(np.conj(z)*w*np.exp(2j*pi*k/n), axis=1)))
    return t
def Freg(n, r):                 # G - 1/(4 pi d) at d -> 0
    return -1/(4*pi**2) + sum(np.exp(2j*pi*r*k/n) * G3(np.cos(2*pi*k/n)) for k in range(1, n))
V = lambda n: 2*pi**2/n
def pts(N):
    a = rng.normal(size=(N, 4)); a /= np.linalg.norm(a, axis=1)[:, None]
    return a[:, ::2] + 1j*a[:, 1::2]
# test 1: RP^3 closed form cot(x)/(4 pi); test 2: spectral sum by averaging: Laplacian of G vanishes away from 0
x = np.linspace(.1, 1.5, 6); z = np.tile([1, 0j], (6, 1)); w = np.stack([np.cos(x)+0j, np.sin(x)+0j], 1)
print("  n=2 closed form cot(x)/4pi, max error", np.abs(G(z, w, 2, 1) - 1/np.tan(x)/(4*pi)).max())
def laplace(n, r, h=1e-3):
    p = pts(1)[0]; q = pts(1)[0]; v = np.array([p[0].real, p[0].imag, p[1].real, p[1].imag])
    B = np.linalg.svd(v[None])[2][1:]; f = lambda u: G(q[None], np.array([[u[0]+1j*u[1], u[2]+1j*u[3]]]), n, r)[0]
    return sum(f(np.cos(h)*v+np.sin(h)*b) + f(np.cos(h)*v-np.sin(h)*b) - 2*f(v) for b in B)/h**2
print("  Laplacian away from the source (should be 0):", [f"{abs(laplace(n, r)):.1e}" for n, r in ((2,1),(4,1),(6,1),(8,3))])
for n, r in ((2,1),(4,1),(6,1),(8,1),(8,3),(12,1),(12,5)):
    a, b = np.array([[1, 0j]]), np.array([[0j, 1]])
    print(f"  n={n:2d} r={r}: regular part at P=P' x V^(1/3) = {Freg(n,r).real*V(n)**(1/3):+.3f}{Freg(n,r).imag:+.0e}i ; circle S1 to circle S2: {abs(G(a,b,n,r)[0]):.0e}")

print("== B. size of the amplitudes, relative to the one at a single point")
alpha = .04
loc = {"IIA, I=7": 7/(8*pi**2*alpha**(1/3)), "IIA, I=11.5": 11.52/(8*pi**2*alpha**(1/3)), "M, C=1": 1/(2*alpha**(1/3))}
print("  F_loc V^(1/3):", {k: round(v, 3) for k, v in loc.items()})
xs = {}
for n, r in ((2,1),(4,1),(6,1),(8,1),(12,1)):
    N = 200000; g = np.abs(G(pts(N), pts(N), n, r))*V(n)**(1/3)
    s = np.linspace(0, 2*pi/n, 402)[1:-1]
    gc = np.abs(G(np.tile([1,0j], (400,1)), np.stack([np.exp(1j*s), 0*s], 1), n, r))*V(n)**(1/3)
    for k, v in loc.items():
        d = abs(v + Freg(n, r)*V(n)**(1/3)); xs[n, k] = (g/d, gc/d)
        print(f"  n={n:2d} {k:11s}: x anywhere on Q: median {np.median(g/d):.2f}, 90% below {np.quantile(g/d,.9):.2f}, P(x<1)={np.mean(g/d<1):.3f} | both on the circle S1: smallest possible {gc.min()/d:.2f}, median {np.median(gc/d):.2f}")

print("== C. ratios of decay rates")
mp, mpi, mpic, mK, mmu = .93827, .13498, .13957, .49761, .10566
W = dict(pi0=.159/2**.5, pip=.159, K0=.0854)   # lattice form factors in GeV^2, physical pion mass (Yoo et al., arXiv 2111.01608, Table VIII; about 20% errors)
def ps(m, l=0): return ((1-((m+l)/mp)**2)*(1-((m-l)/mp)**2))**.5*(1-m**2/mp**2)
RG = 1.05                                    # 10.10 operator over 10.5bar operator in amplitude (hypercharge running, MSSM)
Vud, Vus = .9737, .2245
def rates(x5, y10, xK, RG=RG):               # aligned flavour; x5: 10_1-5_1, y10: 10_1-10_2, xK: 10_1-5_2; 1 = four dimensions
    eL, eR = (1+Vud**2)*RG, x5
    e = W["pi0"]**2*ps(mpi)*(eL**2+eR**2)
    nu = W["pip"]**2*ps(mpic)*x5**2*Vud**2
    K = W["K0"]**2*ps(mK, mmu)*((y10*RG)**2+xK**2)
    return nu/e, K/e, (eL**2-eR**2)/(eL**2+eR**2)
print("  four dimensions, SU(5):    nu pi+/e+ pi0 = %.2f   mu+ K0/e+ pi0 = %.3f   polarisation %.2f" % rates(1,1,1))
print("  four dimensions, SO(10) with equal masses (x=2): %.2f, %.3f, %.2f" % rates(2,1,2))
for (n, k), (g, gc) in xs.items():
    if n in (2, 4, 12):
        for name, a in (("anywhere", g), ("on S1", gc)):
            t = [rates(*rng.choice(a, 3)) for _ in range(20000)]; q = np.quantile(np.array(t), [.16, .5, .84], axis=0)
            print(f"  n={n:2d} {k:11s} {name:8s}: nu/e {q[1,0]:.3f} ({q[0,0]:.3f}-{q[2,0]:.3f})  muK/e {q[1,1]:.4f} ({q[0,1]:.4f}-{q[2,1]:.4f})  pol {q[1,2]:.2f}")

print("== D. four dimensions: smallest Gamma(nu pi+)/Gamma(e+ pi0 + mu+ pi0) for every mixing (symmetric up-quark matrix)")
def U3(p):
    p = np.asarray(p, float)
    a, b, c, d = p[:4]; ca, sa, cb, sb, cc, sc = np.cos(a), np.sin(a), np.cos(b), np.sin(b), np.cos(c), np.sin(c); e = np.exp(1j*d)
    M = np.array([[cb*cc, cb*sc, sb/e], [-ca*sc-sa*sb*cc*e, ca*cc-sa*sb*sc*e, sa*cb], [sa*sc-ca*sb*cc*e, -sa*cc-ca*sb*sc*e, ca*cb]])
    return np.diag(np.exp(1j*p[4:7])) @ M @ np.diag(np.exp(1j*np.array([0, p[7], p[8]])))
CKM = U3([.0418, .0037, .2264, 1.2, 0, 0, 0, 0, 0])
def ratio(p, so10=True, RG=RG):
    V2, V3, V4 = U3(p[:9]), U3(p[9:18]), U3(p[18:27]); ph = np.exp(1j*p[27]); k = np.sin(p[28])**2 if so10 else 0.   # M_X <= M_X' (k <= 1)
    a = ph*CKM[0]                                         # first row of V1 V_UD, V1 = phases
    cL = ph*V2[:, 0] + a[0]*(V2@CKM.conj().T)[:, 0]
    m = a@V4.conj().T@V3
    cR = ph*V3[0] + k*(V4@CKM.conj().T)[0, 0]*m
    cn = a[0]*V3[0] + k*V4[0, 0]*m
    return 2*np.sum(abs(cn)**2)/(RG**2*np.sum(abs(cL[:2])**2)+np.sum(abs(cR[:2])**2))
for so10 in (False, True):
    best = min(minimize(ratio, rng.uniform(-3, 3, 29), args=(so10,), method="L-BFGS-B").fun for _ in range(60))
    print("  SO(10)-type bosons too, not lighter than the SU(5) ones:" if so10 else "  SU(5) bosons only:     ", round(best, 3))

print("== E. lifetime of p -> pi0 e+ in the M-theory case, and what the present limit says about C")
hbar_yr = 6.582e-25/3.156e7
def tau(ampl, A=1.25*2.4): return hbar_yr/(mp/(32*pi)*ps(mpi)*W["pi0"]**2*(ampl*A)**2)   # A: long x short distance factor
MG = 2e16
a4 = 4*pi*alpha/MG**2   # g^2/(2 M^2) for the product of currents; the Fierz identity to scalar form gives 2
print("  check, four dimensions, M_X = 2e16 GeV: %.1e years" % tau(a4*np.hypot(1+Vud**2, 1)))
for L in (8, 16, 48):
    f = {k: tau(a4*(1+Vud**2)*L**(2/3)*v) for k, v in loc.items()}
    print(f"  L={L:2d}:", {k: f"{v:.1e}" for k, v in f.items()}, " limit 2.4e34 gives C <", round((f["M, C=1"]/2.4e34)**.5, 2))
