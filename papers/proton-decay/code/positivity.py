# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# Spectral form of the Klebanov-Witten amplitude at zero momentum transfer:
#   I(theta) = int_0^1 dx/x W(x),  W(x) = prod sqrt(sin pi th_i) [F_i(x) F_i(1-x)]^(-1/2) / (1-x) = int d^3q sum_n w_n(q) x^(q^2+n)
# (a' = 1), w_0 = prod delta_i^(-q_i^2): massless 7d gauge boson with momentum q along Q; w_n: string level n. Claim: w_n(q) >= 0.
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, mpmath as mp
from common import I, lndelta
pi = np.pi; rng = np.random.default_rng(5)
def Fser(a, N):                                  # Taylor coefficients of F(a,1-a;1;x)
    n = np.arange(N); return np.concatenate([[1.], np.cumprod((n+a)*(n+1-a)/(n+1.)**2)])
def inv(f):                                      # power series 1/f
    N = len(f); g = np.zeros(N); g[0] = 1/f[0]
    for k in range(1, N): g[k] = -g[0]*np.dot(f[1:k+1], g[k-1::-1] if k > 0 else [])
    return g
def mul(f, g): return np.convolve(f, g)[:len(f)]
def data(th, N):
    Fi = [Fser(a, N) for a in th]; R = [inv(f) for f in Fi]
    d = mul(mul(R[0], R[1]), R[2])               # 1/(F1 F2 F3)
    t = np.cumsum(d)                             # ... /(1-x)
    A = []
    for r in R:                                  # tau_i(x) = (pi/sin) F_i(1-x)/F_i(x) = ln(delta_i/x) - sum a_n x^n ; sum n a_n x^n = 1/((1-x)F^2) - 1
        c = np.cumsum(mul(r, r)); c[0] = 0; A.append(c/np.maximum(np.arange(N+1), 1))
    return d, t, A
print("== 1. signs of the coefficients (N = 1500)")
N = 1500; worst = [-9, 9, 9]
for k in range(60):
    if k == 0: th = np.array([2/3]*3)
    else:
        u = np.sort(rng.random(2)); s = np.array([u[0], u[1]-u[0], 1-u[1]]); s = np.maximum(s, 1e-3); s /= s.sum(); th = 1-s       # all theta with sum 2 (up to permutations and theta -> 1-theta in pairs)
    d, t, A = data(th, N)
    worst = [max(worst[0], d[1:].max()), min(worst[1], t.min()), min(worst[2], min(a[1:].min() for a in A))]
print("  60 triples with theta_1+theta_2+theta_3 = 2: largest d_k (k>=1) = %.2e (must be <= 0), smallest coefficient of 1/((1-x)F1F2F3) = %.2e, smallest a_n = %.2e" % tuple(worst))
d, t, A = data(np.array([.5,.5,.5]), N)
print("  comparison without supersymmetry, theta = (1/2,1/2,1/2): largest d_k = %.2e, smallest coefficient of 1/((1-x)F1F2F3) = %.2e" % (d[1:].max(), t.min()))
print("  argument of F(x+i0) on the cut, divided by pi*min(theta,1-theta) (proof needs < 1):")
for a in (2/3, .9, .55):
    print("    theta=%.3f:" % a, ["%.3f" % float(abs(mp.arg(mp.hyp2f1(a, 1-a, 1, mp.mpc(x, 1e-15))))/(mp.pi*min(a, 1-a))) for x in (1.001, 1.5, 5, 100, 1e6)])
print("== 2. contributions of the string levels to I at t = 0 (one channel), and lower bounds")
def levels(th, n):                               # level-k part = int_0^inf dt e^(-kt) [x^k] pi^(3/2) prod (s_i - A_i(x))^(-1/2)/((1-x)F1F2F3), s_i = t + ln delta_i
    d, tt, A = data(np.array(th, float), n); l = np.array([float(lndelta(a)) for a in th])
    u, w = np.polynomial.legendre.leggauss(400); out = np.zeros(n+1)
    for uu, ww in zip(u, w):                     # t = y^2, y = z/(1-z)
        z = (uu+1)/2; y = z/(1-z); T = y*y; jac = ww/2*2*y/(1-z)**2
        p = tt.copy()
        for i in range(3):
            s = T+l[i]; g = -A[i]/s; g[0] = 1.; h = np.zeros(n+1); h[0] = 1.       # h = g^(-1/2): g h' = -(1/2) g' h
            for k in range(1, n+1): h[k] = -sum((k-j+j*.5)*g[j]*h[k-j] for j in range(1, k+1))/k if k else 1.
            p = mul(p, h)/np.sqrt(s)
        with np.errstate(under='ignore'): out += jac*pi**1.5*p*np.exp(-np.arange(n+1)*T)
    return out
def split(th):                                   # both halves x<1/2, x>1/2, only the massless 7d gauge boson in each: int d^3q/q^2 2^(1-q^2) prod delta^(-q_i^2)
    l = [lndelta(a) for a in th]; return 2*mp.pi**1.5*mp.quad(lambda u: 2*u/mp.sqrt(mp.fprod([u*u+x for x in l])), [mp.sqrt(mp.log(2)), 3, 30, mp.inf])
for th in ((2/3,2/3,2/3), (.55,.55,.9), (.9,.9,.2), (.95,.95,.1)):
    L = levels(th, 30); i = float(I(th)); s = float(split(th))
    print("  theta", tuple(round(a,3) for a in th), ": I = %.4f ; level 0 (7d gauge boson) %.4f = %.3f I ; levels 1,2,3: %s ; sum to 30: %.3f ; smallest level part %.1e ; gauge boson in both halves: %.4f = %.3f I ; gauge boson in both channels without cutoff: %.3f I"
          % (i, L[0], L[0]/i, np.round(L[1:4], 3), L.sum(), L.min(), s, s/i, 2*L[0]/i))
print("== 3. lower bound with a sharp cutoff Lambda on the momentum along Q, symmetric angles, C/g_s^(1/3) = I/(4 pi^2)")
l = float(lndelta(2/3))
for c in (.25, .5, 1, 2):                        # int_{q<c} d^3q/q^2 delta^(-q^2)
    v = 4*pi*float(mp.quad(lambda q: mp.e**(-l*q*q), [0, c])); print("  Lambda sqrt(a') = %.2f : one channel %.3f, C/g_s^(1/3) >= %.4f   (without form factor: %.4f)   full %.4f" % (c, v, v/(4*pi**2), c/pi, 11.5194/(4*pi**2)))
print("== 4. range of I over the triangle of angles")
best = (0, None); low = (99, None)
for i in range(1, 20):
    for j in range(i, 20):
        k = 40-i-j
        if k >= j:
            s = (i/40, j/40, k/40); v = float(I([1-z for z in s])); best = max(best, (v, s)); low = min(low, (v, s)) if i >= 4 else low
            if (i, j) in ((1,1),(1,19),(2,2),(4,4),(4,18),(8,8),(8,16),(12,14)): print("  brane angles/pi", s, " I = %.3f  C/g_s^(1/3) = %.3f" % (v, v/(4*pi**2)))
print("  largest value on the grid: I = %.4f at" % best[0], best[1], "; symmetric point 11.5194")
print("  smallest value on the grid with all brane angles >= pi/10: I = %.4f, C/g_s^(1/3) = %.3f at" % (low[0], low[0]/(4*pi**2)), low[1])
