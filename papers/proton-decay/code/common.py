# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# Klebanov-Witten integral I(theta) (hep-th/0304079) by a substitution that treats both ends exactly.
import mpmath as mp
mp.mp.dps = 20
def lndelta(a): a = mp.mpf(a); return 2*mp.psi(0,1)-mp.psi(0,a)-mp.psi(0,1-a)
def F(a, x): a = mp.mpf(a); return mp.hyp2f1(a, 1-a, 1, x)
def F1m(a, t):                       # F(a,1-a;1;1-e^-t), logarithmic form for large t
    a = mp.mpf(a)
    if t < 25: return F(a, 1-mp.e**(-t))
    return mp.sin(mp.pi*a)/mp.pi*(t+lndelta(a))
def W(th, t):                        # integrand of I in t = ln(1/x), without the factor 1/(1-x)
    x = mp.e**(-t); p = mp.mpf(1)
    for a in th: p *= mp.sin(mp.pi*mp.mpf(a))/(F(a,x)*F1m(a,t))
    return mp.sqrt(p)
def I(th):                           # I = 2 int_0^1 dx/x W  =  4 int_0^{1/2} dx/(x(1-x)) W /2 ; here: x<1/2 twice
    T = 40; l2 = mp.log(2)
    head = mp.quad(lambda t: W(th,t)/(1-mp.e**(-t)), [l2, 1.5, 4, 10, 20, T])
    ld = [lndelta(a) for a in th]
    tail = mp.pi**1.5*mp.quad(lambda u: 2*u/mp.sqrt(mp.fprod([u*u+l for l in ld])), [mp.sqrt(T), 30, 300, mp.inf])
    return 2*(head+tail)
