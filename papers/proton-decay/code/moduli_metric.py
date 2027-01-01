# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# The metric on the space of values of one chiral field Phi at a conical point, K = K(x), x = ln|Phi|^2.
#   mu = K'(x), phi(mu) = K''(x).  Near Phi = 0:  phi = mu - 2 G mu^2 + ...,  L = -(G/2) J.J (four fermions at zero momentum).
#   Large mu, type IIA: Lawlor neck,      phi = (3/2) mu/x,  x = 2*(area)/(2 pi a')
#   Large mu, M-theory: Bryant-Salamon,   phi = (4/3) mu/x,  x = 2*T_M2*(regularised volume of the R^3 fibre)
#   2 pi mu = tension of the BPS string (D4 on the 3-ball in the neck; M5 on the four-sphere or CP^2).
# If the curvature -phi''/2 is largest at Phi = 0, then 2G >= (mu - phi(mu))/mu^2 for every mu.
import mpmath as mp
from scipy.optimize import fsolve
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import I, lndelta
mp.mp.dps = 20; pi = mp.pi
def P(a, y):                                    # (prod(1+a_k y^2) - 1)/y^2
    e1 = sum(a); e2 = a[0]*a[1]+a[0]*a[2]+a[1]*a[2]; e3 = a[0]*a[1]*a[2]; return e1+e2*y*y+e3*y**4
def angles(a): return [2*mp.quad(lambda y: ak/((1+ak*y*y)*mp.sqrt(P(a,y))), [0,1,10,mp.inf])/pi for ak in a]   # in units of pi, sum = 1
def area(a): return mp.quad(lambda y: 1/mp.sqrt(P(a,y)), [0,1,10,mp.inf])
def solve(t):                                   # a1, a2 with a3 = 1; floats, y = s0 sinh(w)
    import numpy as np; from scipy.integrate import quad
    def ang(b):
        b = [float(z) for z in b]; s0 = 1/np.sqrt(min(b))
        P0 = lambda y: sum(b)+(b[0]*b[1]+b[0]*b[2]+b[1]*b[2])*y*y+b[0]*b[1]*b[2]*y**4
        def f(w, k): y = s0*np.sinh(w); return b[k]/((1+b[k]*y*y)*np.sqrt(P0(y)))*s0*np.cosh(w)
        return [2*(quad(f,0,2,(k,),epsabs=0,epsrel=1e-12,limit=400)[0]+quad(f,2,40,(k,),epsabs=1e-16,epsrel=1e-12,limit=400)[0])/np.pi for k in range(3)]
    t = [float(z) for z in t]
    g = lambda v: [np.log(ang([np.exp(v[0]),np.exp(v[1]),1.])[k]/t[k]) for k in (0,1)]
    v0 = [0. if abs(t[k]-t[2])<1e-9 else np.log(min(.9,4*t[k]**2)) for k in (0,1)]
    s = fsolve(g, v0, xtol=1e-12); assert max(map(abs,g(s)))<1e-8, (t, g(s))
    return [mp.mpf(np.exp(s[0])), mp.mpf(np.exp(s[1])), mp.mpf(1)]
print("== 1. type IIA. Units a' = 1, g^2 = g_D6^2 = (2pi)^4 g_s; G = 2 pi g_s a' I = g^2 I/(2pi)^3")
a = [mp.mpf(1)]*3; A = area(a)
print("  symmetric neck Im z^3 = rho^3: sum of angles", mp.nstr(sum(angles(a)),10), " area/rho^2 =", mp.nstr(A,10), " closed form B(1/6,1/2)/6 =", mp.nstr(mp.beta(mp.mpf(1)/6,.5)/6,10))
c = mp.beta(mp.mpf(1)/6,.5)/3
# a_k = 1/rho^2 for the symmetric case: mu = (2/3) rho^3/g^2 (D4 tension times volume/2pi), x = area/pi
print("  direct kinetic term: K'' = N1/(2g^2), N1 = 4pi rho/c =", mp.nstr(4*pi/c,8), "; from (3/2)mu/x:", mp.nstr(2*mp.mpf(3)/2*(mp.mpf(2)/3)/(A/pi),8))
def lower(t):
    a = solve(t); A = area(a); x0 = A/pi; mu0 = (mp.mpf(2)/3)/mp.sqrt(a[0]*a[1]*a[2])     # mu in units 1/g^2
    # mu = mu0 (x/x0)^{3/2}; 2G >= (1-3/(2x))/mu, best x = 5/2
    mu = mu0*(mp.mpf(5)/2/x0)**1.5
    Glow = mp.mpf(1)/5/mu; Gint = mp.mpf(1)/3/(mu0*(mp.mpf(3)/2/x0)**1.5)                # Gint: phi = mu (1+mu/mu_c)^(-2/3)
    return Glow*(2*pi)**3, Gint*(2*pi)**3
rat = []
print("  brane angles (sum 1, KW: theta = 1-t)   I (string)   I_low (largest curvature at 0)   I_int (interpolation)   I/I_low   I/I_int")
third = mp.mpf(1)/3
for t in [(third,third,third),(.2,.4,.4),(.3,.3,.4),(.1,.35,.55),(.1,.45,.45),(.25,.25,.5),(.2,.3,.5),(.1,.3,.6),(.2,.2,.6),(.1,.1,.8),(.05,.15,.8),(.05,.05,.9),(.02,.49,.49),(.02,.18,.8),(.01,.01,.98),(.002,.002,.996)]:
    t = [mp.mpf(z) for z in t]; i = I([1-z for z in t]); lo, mid = lower(t); rat.append((i/lo, i/mid))
    print("   (%.3f,%.3f,%.3f)   %8.4f   %8.4f   %8.4f   %.3f   %.3f" % (*t, i, lo, mid, i/lo, i/mid))
print("  range of I/I_low: %.3f - %.3f ; of I/I_int: %.3f - %.3f" % (min(r[0] for r in rat), max(r[0] for r in rat), min(r[1] for r in rat), max(r[1] for r in rat)))
print("== 2. M-theory. Units M11 = 1: 2 kappa^2 = (2pi)^8, T_M2 = (2pi)^-2, T_M5 = (2pi)^-5; C = G/(8 pi^3)")
k2 = (2*pi)**8/2; T = (2*pi)**-2; T5 = (2*pi)**-5
cM = -mp.beta(-mp.mpf(3)/4, mp.mpf(3)/2)/4
chk = pi*(-mp.mpf(1)/3+mp.quad(lambda r: r*r*(mp.sqrt(1-r**-4)-1), [1,2,10,mp.inf]))
print("  regularised fibre volume / r0^3 =", mp.nstr(chk,10), " closed form -pi c_M =", mp.nstr(-pi*cM,10))
print("  Dirac: T_M5 - 2pi/(2 kappa^2 T_M2) =", mp.nstr(T5-2*pi/(2*k2*T),5))
for name, v, A2 in (("cone on CP^3 (zero section S^4)", 2*pi**2/3, mp.mpf(1)/2), ("cone on SU(3)/U(1)^2 (zero section CP^2)", pi**2/2, mp.mpf(1)/4)):
    # mu = T5 v r0^4/(2pi), x = 2 T pi cM r0^3
    mu = lambda r: T5*v*r**4/(2*pi); x = lambda r: 2*T*pi*cM*r**3
    N = 4*v/(3*pi*cM)                                                  # int |omega|^2 = N r0, omega harmonic with period 1 on the fibre
    print(" ", name, ": K'' from the kinetic term / (4/3)mu/x =", mp.nstr(N/(4*k2*T*T)/(mp.mpf(4)/3*mu(1)/x(1)),12))
    r1 = (mp.mpf(7)/3/x(1))**(mp.mpf(1)/3); r2 = (mp.mpf(4)/3/x(1))**(mp.mpf(1)/3)
    lo = mp.mpf(3)/14/mu(r1)/(8*pi**3); mid = mp.mpf(3)/8/mu(r2)/(8*pi**3)
    print("    C_low = %.4f (at r0 = %.2f/M11, membrane action %.3f)   C_int = %.4f   C_int x (IIA ratio at the symmetric angles) = %.3f   C_low x (IIA ratio) = %.3f" % (lo, r1, x(r1)/2, mid, mid*rat[0][1], lo*rat[0][0]))
    print("    weaker values of (mu - phi)/(2 mu^2) at larger r0:", ", ".join("r0=%.1f: C >= %.3f" % (r, (1-mp.mpf(4)/3/x(r))/(2*mu(r))/(8*pi**3)) for r in (3,3.5,4,5,6)))
    print("    n branes on each locus (cone/Z_n), (c1 + n c2)/(8 pi^3) for n = 1..5:  low", [float(mp.nstr(lo*n**(-mp.mpf(1)/3),3)) for n in range(1,6)], " scaled by the IIA ratio", [float(mp.nstr(lo*rat[0][0]*n**(-mp.mpf(1)/3),3)) for n in range(1,6)])
