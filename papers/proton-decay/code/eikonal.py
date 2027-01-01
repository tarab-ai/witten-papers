# Context (true and complete): theoretical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# High energy, t = 0: two particles of one 10 of SU(5) at the same point of R^7 = R^4 x Q (flat), 4d impact parameter b, units M11 = 1.
# One-graviton phase chi_g = kappa^2 s G9(b)/2 (11d), one-gauge-boson phase chi_R = -(T.T)_R g7^2 G5(b) (7d), S_R = exp(i chi_g + i chi_R).
# f_R = M/s = 2 i int d^2b (1 - S_R). Question: does f_24 - f_75 go to 0?
import numpy as np, math
np.set_printoptions(legacy="1.25")
from scipy.special import j0
pi = math.pi; kap2 = (2*pi)**8/2; g2 = 32*pi**4
G9 = math.gamma(3.5)/(4*pi**4.5); G5 = math.gamma(1.5)/(4*pi**2.5)
ag = kap2*G9/2; ac = g2*G5; TT = {'1':-3.6,'24':-1.1,'75':.4,'5bar':-2.4,'45':-.4,'50':.6}
print("chi_g = %.1f s/b^7 , chi_R = -(T.T)_R * %.4f/b^3 (4 pi^2 = %.4f)" % (ag, ac, 4*pi*pi))
def diff(s, R1, R2, Rbh=0.):                          # 2 i int d^2b (S_R2 - S_R1) = f_R1 - f_R2
    A, c1, c2 = ag*s, -TT[R1]*ac, -TT[R2]*ac
    if Rbh == 0:                          # u = 1/b rotated by pi/14: exp(i A u^7) -> exp(-A r^7)
        ro = np.exp(1j*pi/14); top = (60/A)**(1/7)*1.6; x, w = np.polynomial.legendre.leggauss(400); r = top*(x+1)/2; u = r*ro
        return complex((w*top/2*4j*pi*ro*u**-3*(np.expm1(1j*c2*u**3)-np.expm1(1j*c1*u**3))*np.exp(-A*r**7)).sum())
    # black disc: S = 0 for b < Rbh
    top = 1/Rbh; u = np.linspace(0, top, 400001)[1:]; du = u[1]-u[0]; y = 4j*pi*u**-3*np.exp(1j*A*u**7)*(np.exp(1j*c2*u**3)-np.exp(1j*c1*u**3)); return (y.sum()-y[-1]/2+4j*pi*1j*(c2-c1)/2)*du
K0 = 3*g2/(4*pi)*math.gamma(8/7)
print("== 1. f_24 - f_75 at t = 0; asymptotic law 3 g7^2/(4 pi) Gamma(8/7) (chi_g b^7)^(-1/7) exp(i pi/14); in units of C: multiply by M11^2/(32 pi^3 * 1.5)")
un = 1/(32*pi**3*1.5)
for E in (1,3,10,30,100,1e3,1e4,1e6):
    s = E*E; d = diff(s,'24','75'); as_ = K0*(ag*s)**(-1/7)*np.exp(1j*pi/14); RB = (16*pi*kap2/(8*pi)*E/(9*2*pi**5/math.gamma(5)))**(1/8); d2 = diff(s,'24','75',RB)
    print("  E = %8g: %.4f %+.4f i , law %.4f %+.4f i ; gravity phase = 1 at b = %.2f, black-hole radius %.2f ; with S = 0 inside it: %.4f %+.4f i" % (E, d.real*un, d.imag*un, as_.real*un, as_.imag*un, (ag*s)**(1/7), RB, d2.real*un, d2.imag*un))
print("== 2. without gravity: f_24 - f_75 does not depend on s:", end=' ')
c1, c2 = 1.1*ac, -.4*ac                              # int d^2b (exp(i c2/b^3) - exp(i c1/b^3)) = pi Gamma(1/3) [(-i c1)^(2/3) - (-i c2)^(2/3)] * (-1)... computed by rotation of each term
I = lambda c: -pi*math.gamma(1/3)*abs(c)**(2/3)*np.exp(-1j*np.sign(c)*pi/3)   # int d^2b (exp(i c/b^3) - 1)
v = 2j*(I(c2)-I(c1))*un; print("%.4f %+.4f i" % (v.real, v.imag))
print("== 3. fixed order: one graviton times one gauge boson, b > b0: 2i int d^2b (i chi_g)(i chi_75 - i chi_24) ~ s/b0^8 : grows like s; the sum over all gravitons falls like s^(-1/7)")
for b0 in (1,3): print("  b0 = %d: coefficient of s in units of C: %.3g" % (b0, abs(-2*2*pi*ag*1.5*ac/8/b0**8)*un))
print("== 4. high-energy part of the sum rule, C_high(E0) = (1/32 pi^4) int_{E0^2} ds/s [2/3 (sigma_24 - sigma_75) + 1/3 (sigma_5bar - sigma_50)], by the eikonal formula")
def Chigh(E0, bh):
    f = lambda L: (lambda s, RB: (2/3*diff(s,'24','75',RB).imag+1/3*diff(s,'5bar','50',RB).imag))(math.exp(L), (16*pi*kap2/(8*pi)*math.exp(L/2)/(9*2*pi**5/math.gamma(5)))**(1/8) if bh else 0.)
    L0 = 2*math.log(E0); xs, ws = np.polynomial.legendre.leggauss(24); tot = 0; edges = [L0,L0+3,L0+8,L0+18,L0+38,L0+78]
    for a,b in zip(edges,edges[1:]): tot += sum(w*f((a+b)/2+(b-a)/2*x) for x,w in zip(xs,ws))*(b-a)/2
    return tot/(32*pi**4), f(edges[-1])*7/(32*pi**4)
for E0 in (2,3,5,10,30,100):
    a = Chigh(E0,0); b = Chigh(E0,1); law = 2/3*2*7/pi*math.sin(pi/14)*K0/(ag*E0*E0)**(1/7)/(32*pi**3)
    print("  E0 = %4d M11: eikonal %.4f (of it beyond the computed range %.1e) ; black disc inside: %.4f ; asymptotic law %.4f = %.4f/(M11 b0), b0 = %.2f" % (E0, sum(a), a[1], sum(b), law, law*(ag*E0*E0)**(1/7), (ag*E0*E0)**(1/7)))
print("== 5. sign of the integrand at each energy (eikonal): sigma_24 - sigma_75 and sigma_5bar - sigma_50, units 1/M11^2")
for E in (1,2,3,5,10,100): print("  E = %4g: %.1f , %.1f ; with black disc %.1f , %.1f" % ((E,)+tuple(diff(E*E,*p).imag for p in (('24','75'),('5bar','50')))+tuple(diff(E*E,*p,(16*pi*kap2/(8*pi)*E/(9*2*pi**5/math.gamma(5)))**(1/8)).imag for p in (('24','75'),('5bar','50')))))
print("== 6. fixed t = -q^2 < 0: 2 int d^2b J0(q b) exp(i chi_g) (chi_24 - chi_75), q = 1/2, first order in the gauge phase; b below 0.45 (chi_g b^7)^(1/7) cut off smoothly")
def dt(s, q, cut=.45):
    A = ag*s; b0 = A**(1/7); b = np.linspace(.25*b0, 400+30*A**(1/8), 4000001)
    y = 4*pi*1.5*ac/b**2*j0(q*b)*np.exp(1j*A/b**7)*(1-np.exp(-(b/(cut*b0))**12)); return y.sum()*(b[1]-b[0])
old = None
for s in (1e2,1e4,1e6,1e8,1e10):
    v = abs(dt(s,.5))*un; v2 = abs(dt(s,.5,.55))*un; A = ag*s; bs = (7*A/.5)**(1/8); sp_ = 4*pi*1.5*ac/bs**2*math.sqrt(1/(2*pi*.5*bs))*math.sqrt(2*pi*bs/(8*.5))*un
    print("  s = %.0e: %.3e (other cut %.3e) ; stationary point b = %.1f gives %.3e (law s^(-1/4)) ; exponent from the last two: %s" % (s, v, v2, bs, sp_, "" if old is None else "%.3f" % (math.log(v/old)/math.log(100)))); old = v
