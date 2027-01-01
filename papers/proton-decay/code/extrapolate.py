# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# The step to the tip: what follows from C = A z (1 - a z^3 + ...) and a finite limit.
import numpy as np
from scipy import special as sf
A = np.sqrt(np.pi)/2; a10, a1 = 6.338, 5.836                                      # tadpole.out
r = lambda a, k: A*(k*a)**(-1/3)
print("1. Classes of functions.  F = C^3 as a function of w = z^3:  F'(0) = A^3, F''(0) = -6 a A^3.  Jensen's inequality:")
for lab, k in (("F = sum of w/(1+s w), weights > 0 (Stieltjes type):  limit >= A (3a)^(-1/3)", 3), ("F' = sum of exp(-s w), weights > 0 (Bernstein):        limit >= A (6a)^(-1/3)", 6), ("F' >= 0 convex:                                         limit >= A (12a)^(-1/3)", 12)):
    print("   %s   10: %.3f   one field: %.3f" % (lab, r(a10,k), r(a1,k)))
print("   C increasing and only the first correction kept: C >= max = (3/4) A (4a)^(-1/3) = %.4f at z = %.3f (10)" % (.75*r(a10,4), (4*a10)**(-1/3)))
print("2. Two-loop coefficient: C = A z (1 - a z^3 + c a^2 z^6 ...), form (1 + 6 a w + 9 b a^2 w^2)^(-1/6), c = 3.5 - 1.5 b (root form: c = 2)")
for c in (-4., -1., 0., 1., 2., 2.5, 3., 3.3): b = (3.5-c)/1.5; print("   c = %4.1f   limit for the 10: %.3f   ratio to root form %.3f" % (c, r(a10,3)*b**(-1/6), b**(-1/6)))
print("3. Calibration.  f = z (1 - a z^p ..) -> const.  ratio = limit/(p a)^(-1/p);  R3 = ratio^(p/3) is the ratio the same shape would give for p = 3")
def radial(N, n, lev=0, M=260):
    """lowest levels (l = 0) of p^2 + r^(2n) in N dimensions, oscillator basis"""
    al = N/2-1; k = np.arange(M); X = np.diag(2*k+al+1)-np.diag(np.sqrt(k[1:]*(k[1:]+al)),1)-np.diag(np.sqrt(k[1:]*(k[1:]+al)),-1); Om = {2:3.6,3:5.,4:6.}[n]
    P = Om*(2*np.diag(2*k+al+1)-X); H = P+np.linalg.matrix_power(X/Om, n); m = M-2*n-2; return np.linalg.eigvalsh(H[:m,:m])[lev]
def first(N, n, lev):
    """E = w (2(2 lev)+N + e1 w^-(n+1)): e1 = <r^(2n)> in the level for frequency 1"""
    al = N/2-1; M = lev+2*n+4; k = np.arange(M); X = np.diag(2*k+al+1)-np.diag(np.sqrt(k[1:]*(k[1:]+al)),1)-np.diag(np.sqrt(k[1:]*(k[1:]+al)),-1); return np.linalg.matrix_power(X,n)[lev,lev], 4*lev+N
rows = []
for n in (2,3,4):
    for lev in (0,1,4):
        e1, e0 = first(1,n,lev); E = radial(1,n,lev); p = n+1; rows.append(("level %d of p^2 + w^2 x^2 + x^%d" % (2*lev,2*n), p, e1/e0, e0/E))
rows += [("x/(1+x)", 1, 1., 1.), ("1 - exp(-x)", 1, .5, 1.), ("tanh x", 2, 1/3, 1.), ("erf", 2, 1/3, np.sqrt(np.pi)/2), ("arctan", 2, 1/3, np.pi/2), ("coth x - 1/x (times 3)", 2, 1/15, 3.), ("I1/I0 (times 2)", 2, 1/8, 2.),
         ("I2/I1 (times 4)", 2, 1/24, 4.), ("sin of tanh-type: gd x", 2, 1/6, np.pi/2), ("x/sqrt(1+x^2)", 2, .5, 1.)]
g = np.linspace(0,40,400001); tr = lambda y: np.sum((y[1:]+y[:-1])/2)*(g[1]-g[0])
def d0(n):                                                                        # zero-dimensional: <x^2> for exp(-w x^2/2 - x^(2n)); f = 1/<x^2>^(-1).. as function of z = 1/w
    x = g/8; m = lambda j: tr(x**j*np.exp(-x**(2*n))); m2 = m(2)/m(0); df = lambda q: np.prod(np.arange(1,2*q,2)*1.); return df(n+1)-df(n), m2
for n in (2,3): a_, lim = d0(n); rows.append(("<x^2> of exp(-w x^2/2 - x^%d)" % (2*n), n, a_, lim))
R = []
for (lab,p,a_,lim) in rows:
    q = lim/(p*a_)**(-1/p); R.append(q**(p/3)); print("   %-36s p = %d   ratio %.3f   R3 = %.3f" % (lab, p, q, R[-1]))
R = np.array(R); print("   %d functions: R3 from %.3f to %.3f, median %.3f" % (len(R), R.min(), R.max(), np.median(R)))
print("   harmonic map (../constant-c): ratio 0.813 for a constant ~ (2G)^(-2/3): R3 = %.3f" % (.8129**.5))
print("   type IIA disc amplitude along pi(e,e,1-2e): not of this kind: the gradient ratio tan(2 pi e)/tan(pi e) changes with e, e ends at 1/2 and the amplitude goes back to 0 there.")
print("4. The other route for the cone on CP^3: bound 0.188 times (true value)/(bound) where the truth is known: type IIA 2.55-2.92 (../constant-c/moduli_metric.out)")
G2 = 1/(2*np.sqrt(np.pi)); m = np.linspace(1.75,40,400000); b = ((m-1.4423*m**(1/3))/m**2).max()
print("   harmonic map (small angles): bound %.4f, true %.4f, ratio %.2f" % (b, G2, G2/b)); print("   -> C(CP3) = %.2f to %.2f;  root form %.3f needs the ratio %.2f;  range of the note 0.27-0.42" % (.188*2.55, .188*2.92, r(a1,3), r(a1,3)/.188))
print("5. Meaning of z.  Local gradient at the point against the gradient far away, one charged field, q = 1")
x, w = np.polynomial.legendre.leggauss(80); cc = (x+1)/2; w = w/2; y = np.arange(-14,16,.05); t = np.exp(y); ka = np.array([1.,1.,2.]); ga = ka[:,None]*np.tanh(ka[:,None]*t)
B = ((1-cc**2)[:,None]/(4*ga[0])+(cc**2)[:,None]/(4*ga[2]))**-1.5; Iz = np.sum(.05*t/t**2*(w*cc**2@B)); Ix = np.sum(.05*t/t**2*(w*(1-cc**2)/2@B)); c0 = (2*np.pi)**4/(8*np.pi**2)/(8*np.pi**1.5)
ez, ex = c0*Iz/2, -c0*Ix; print("   w_zz(0) = 2 mu (1 %+.2f z^3),  w_xx(0) = -mu (1 %+.2f z^3)" % (ez, ex))
for lab, e in (("z from w_zz(0)", ez), ("z from w_xx(0)", ex), ("z from the geometric mean", (ez+2*ex)/3)): print("   %-28s first coefficient %.2f instead of %.2f, limit of the root form %.3f instead of %.3f" % (lab, a1+e/2, a1, r(a1+e/2,3) if a1+e/2 > 0 else np.nan, r(a1,3)))
