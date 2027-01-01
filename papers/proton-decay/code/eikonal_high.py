# Context (true and complete): theoretical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# C_high(E0) of eikonal.py as a function, for inequality.py (same formulas).
import numpy as np, math
from scipy.special import j0
pi = math.pi; kap2 = (2*pi)**8/2; g2 = 32*pi**4
G9 = math.gamma(3.5)/(4*pi**4.5); G5 = math.gamma(1.5)/(4*pi**2.5)
ag = kap2*G9/2; ac = g2*G5; TT = {'1':-3.6,'24':-1.1,'75':.4,'5bar':-2.4,'45':-.4,'50':.6}
def diff(s, R1, R2, Rbh=0.):                          # 2 i int d^2b (S_R2 - S_R1) = f_R1 - f_R2
    A, c1, c2 = ag*s, -TT[R1]*ac, -TT[R2]*ac
    if Rbh == 0:                          # u = 1/b rotated by pi/14: exp(i A u^7) -> exp(-A r^7)
        ro = np.exp(1j*pi/14); top = (60/A)**(1/7)*1.6; x, w = np.polynomial.legendre.leggauss(400); r = top*(x+1)/2; u = r*ro
        return complex((w*top/2*4j*pi*ro*u**-3*(np.expm1(1j*c2*u**3)-np.expm1(1j*c1*u**3))*np.exp(-A*r**7)).sum())
    # black disc: S = 0 for b < Rbh
    top = 1/Rbh; u = np.linspace(0, top, 400001)[1:]; du = u[1]-u[0]; y = 4j*pi*u**-3*np.exp(1j*A*u**7)*(np.exp(1j*c2*u**3)-np.exp(1j*c1*u**3)); return (y.sum()-y[-1]/2+4j*pi*1j*(c2-c1)/2)*du
def Chigh(E0, bh=0):
    f = lambda L: (lambda s, RB: (2/3*diff(s,'24','75',RB).imag+1/3*diff(s,'5bar','50',RB).imag))(math.exp(L), (16*pi*kap2/(8*pi)*math.exp(L/2)/(9*2*pi**5/math.gamma(5)))**(1/8) if bh else 0.)
    L0 = 2*math.log(E0); xs, ws = np.polynomial.legendre.leggauss(24); tot = 0; edges = [L0,L0+3,L0+8,L0+18,L0+38,L0+78]
    for a,b in zip(edges,edges[1:]): tot += sum(w*f((a+b)/2+(b-a)/2*x) for x,w in zip(xs,ws))*(b-a)/2
    return (tot+f(edges[-1])*7)/(32*pi**4)
