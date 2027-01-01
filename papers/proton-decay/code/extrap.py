# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# Sections C, D, E, F of second-order.md: forms F1, F3 written again; the 22 functions; C-like test functions; application with the kappa of kappa.py.
import numpy as np, mpmath as mp
from scipy.optimize import brentq
from scipy.integrate import quad
pi = np.pi
def F1(A,a,p=3): return A*(p*a)**(-1/p)
def F3(A,a,kap,p=3,r=2,tf=1.):                         # C^-p = (Az)^-p + R + s (z^p+t)^(-r/p), t = tf/(p a); s from the approach C = Ci - kap z^-r
    f = lambda c: c**-p+(p*kap*c**(-p-1)-(1/A**p if r == p else 0))*(p*a/tf)**(r/p)-p*a/A**p
    lo = F1(A,a,p)*.2; g = np.geomspace(lo,F1(A,a,p)*60,4000); v = np.array([f(x) for x in g]); i = np.where(v[:-1]*v[1:] <= 0)[0]; return brentq(f,g[i[0]],g[i[0]+1])
def D3(A,a,kap): Ci = F3(A,a,kap); return 2*a*a+(A**3/3)*(2/3)*3*kap*Ci**-4*(3*a)**(5/3)          # z^6 coefficient that F3 implies
print("1. the 22 functions of wider_tests.py: p, r, and what they share with C (p = 3, r = 2, kappa > 0)")
S = []
def osc(m,n,N=120):
    k = np.arange(N); x = np.diag(np.sqrt(k[1:]/2),1); x = x+x.T; x2 = x@x; c = (m+1)/2; L = {2:2.,3:2.5,4:3.}[m]
    e1 = np.linalg.matrix_power(x2,m)[n,n]/(2*n+1); H = (np.diag(2*k+1.)-x2)*L+np.linalg.matrix_power(x2/L,m); w,v = np.linalg.eigh(H[:N-10,:N-10]); c = v[:,n]
    return e1, (2*n+1)*(c@(x2[:N-10,:N-10]/L)@c)/w[n]**2, (2*n+1)/w[n]
for m in (2,3,4):
    for n in (0,2,8): S.append(("level %d, x^%d" % (n,2*m),m+1,2)+osc(m,n))
def mom(m):
    G = lambda j: np.prod(np.arange(2*j-1,0,-2.)) if j else 1.; J = lambda j: quad(lambda x: x**j*np.exp(-x**(2*m)),0,np.inf)[0]; c = J(2)/J(0); return G(m+1)-G(m), .5*(J(4)/J(0)-c*c), c
S += [("moment x^4",2,1)+mom(2),("moment x^6",3,1)+mom(3),("x/(1+x)",1,1,1,1,1),("1-exp(-x)",1,1,.5,0,1),("tanh",2,2,1/3,0,1),("erf",2,2,1/3,0,np.sqrt(pi)/2),("arctan",2,1,1/3,1,pi/2),("3(coth-1/x)",2,1,1/15,3,3),
      ("2 I1/I0",2,1,1/8,1,2),("4 I2/I1",2,1,1/24,6,4),("x/sqrt(1+x^2)",2,2,.5,.5,1),("gd",2,2,1/6,0,pi/2)]
r1 = []; r3 = []
for n,p,r,a,kap,Ci in S: r1.append((Ci/F1(1,a,p))**(p/3)); r3.append((Ci/F3(1,a,kap,p,r))**(p/3))
r1.append(.813**.5); r3.append(1.290**.5)
print("   F1 %.3f ... %.3f median %.3f;  F3 %.3f ... %.3f median %.3f   (note: 0.79-2.28, 1.19; 0.89-1.24, 1.00)" % (min(r1),max(r1),np.median(r1),min(r3),max(r3),np.median(r3)))
print("   with p = 3 and r = 2: %s  -> 3 levels of one oscillator, ratios F3 %s" % ([s[0] for s in S if s[1:3] == (3,2)], ["%.3f" % r3[i] for i,s in enumerate(S) if s[1:3] == (3,2)]))
print("   kappa = 0 (no power at the far end): %s" % [s[0] for s in S if s[4] == 0])
print("2. new test functions with p = 3, r = 2, kappa > 0; h = kappa A^2/F1^3 (C: 1.3 for the 10 with kappa = 0.061)")
T = []
def add(name,f,A=None,lim=None,zs=.02,zl=300.):
    g = lambda z: f(z)/z
    if A is None: A = g(mp.mpf(zs)/50)
    a = float((1-g(mp.mpf(zs))/A)/mp.mpf(zs)**3); Ci = lim if lim else None; C2, C4 = f(mp.mpf(zl)), f(mp.mpf(2*zl)); kap = float((C4-C2)/(mp.mpf(1)/zl**2-mp.mpf(1)/(4*zl**2))); Ci = float(C4+kap/(4*zl**2)); A = float(A)
    q1 = Ci/F1(A,a); q3 = Ci/F3(A,a,kap); T.append((name,q1,q3,kap*A*A/F1(A,a)**3)); print("   %-58s F1 %.3f   F3 %.3f   h = %.2f" % (name,q1,q3,T[-1][3]))
mp.mp.dps = 30
gap = lambda c: (lambda z: 1/mp.findroot(lambda M: M**3-M/mp.mpf(z)**2-c,(1/mp.mpf(z),1/mp.mpf(z)+c) if z < 1 else (mp.mpf(c)**(mp.mpf(1)/3),mp.mpf(c)**(mp.mpf(1)/3)*1.1)))
add("gap equation M^3 = M/z^2 + 1, f = 1/M",gap(1))
def qm(N,obs):                                        # p^2 + r^2/z^2 + r^4 in N dimensions, l = 0
    def f(z):
        z = float(z); n = 200; k = np.arange(n); al = N/2-1; Om = (1/z**3+6.)**(1/3) if z < 50 else 6**(1/3); Om = np.sqrt(1/z**2+Om**2)
        X = (np.diag(2*k+al+1)-np.diag(np.sqrt(k[1:]*(k[1:]+al)),1)-np.diag(np.sqrt(k[1:]*(k[1:]+al)),-1))/Om; P = 2*Om*np.diag(2*k+al+1)-Om**2*X; H = (P+X/z**2+X@X)[:n-5,:n-5]; w,v = np.linalg.eigh(H); c = v[:,0]; X = X[:n-5,:n-5]
        return obs(w[0],c@X@c,c@X@X@c,N)
    return f
for N in (1,3,10): add("<r^2> in p^2 + r^2/z^2 + r^4, N = %d" % N,qm(N,lambda e,x,x2,n: 2*x/n),A=1.,zs=.03,zl=60.)
for N in (1,3): add("<r^4>^(1/2), N = %d" % N,qm(N,lambda e,x,x2,n: np.sqrt(x2*4/(n*(n+2)))),A=1.,zs=.03,zl=60.)
print("   exchange model of C: density exp(-2 int m dr) r^2 dr of an M2-brane of mass m = mb x z^2 outside, r^2/4 pi inside; C = <R(max)>, R = resistance of route A")
def toy(nsig,c1=.2252,mb=1/.7603,wt=1.):
    def f(z):
        z = float(z); L0 = 4*pi*z*z; sc = min((mb*z*z)**-.5,(6*pi)**(2/3)/(L0*mb)); u = np.linspace(-16,3.2,60001); x = sc*np.exp(u); dx = x*(u[1]-u[0]); be = L0*mb/x
        g = np.sqrt(1+be/4); r = np.cumsum(g*dx)+np.sqrt(L0*mb*x[0]); sig = {2:np.sqrt(1+wt*be), 4:(1+8*c1*wt*L0/x+(wt*be)**2)**.25, 8:(1+16*c1*wt*L0/x+(wt*be)**4)**.125}[nsig]
        W = np.cumsum(2*mb*z*z*x*g*dx); rho = np.exp(-W)*r*r*g*dx; rho /= rho.sum(); cum = np.cumsum(rho)-.5*rho
        tail = quad(lambda s: 1/{2:np.sqrt(1+wt*L0*mb*s), 4:(1+8*c1*wt*L0*s+(wt*L0*mb*s)**2)**.25, 8:(1+16*c1*wt*L0*s+(wt*L0*mb*s)**4)**.125}[nsig],0,1/x[-1])[0]
        ker = dx/(x*x*sig); R = np.cumsum(ker[::-1])[::-1]-.5*ker+tail; return 2*np.sum(rho*cum*R)
    return f
for ns in (2,4,8):
    f = toy(ns); Ci = 2*float(mp.quad(lambda x: mp.e**(-x)*mp.gammainc(1,0,x)*x**(-mp.mpf(1)/3),[0,1,5,40])/(6*mp.pi)**(mp.mpf(1)/3)*2); A_ = f(1e-3)/1e-3
    print("      sigma^%d: C/z at small z %.4f; (C/(Az)-1)/z^3 at z = 0.05: %+.2f (one loop: -5.84); C at z = 0.25, 1, 4: %s, limit %.3f; kappa from z = 8: %.3f" % (ns,A_,(f(.05)/.05/A_-1)/.05**3," ".join("%.3f" % f(z) for z in (.25,1,4)),Ci,(Ci-f(8.))*64))
print("      the classical exchange alone has the wrong sign at order z^3: the loops dominate there, so the model is no test function for the step; its limit has no loop correction")
q1 = [t[1] for t in T]; q3 = [t[2] for t in T]; print("   this set: F1 %.3f ... %.3f;  F3 %.3f ... %.3f" % (min(q1),max(q1),min(q3),max(q3)))
print("   one-parameter gap families M^2 = 1/z^2 + 1/M + c M^(-k), f = 1/M: p = 3, r = 2, a = 1/2, kappa > 0, every h")
res = {}
for k in (4,7,10):
    lo = []
    for c in np.concatenate([-np.geomspace(1,1e-6,4000),[0.],np.geomspace(1e-3,50,200)]):
        G = lambda M: M*M-1/M-c*M**-k; ms = np.geomspace(20,.3,3000); v = G(ms); i = np.where(v[:-1]*v[1:] < 0)[0]
        if len(i) == 0: continue
        M = brentq(G,ms[i[0]+1],ms[i[0]]); dG = 2*M+1/M**2+c*k*M**(-k-1)
        if dG > 0: lo.append((c,1/M/F1(1,.5),1/M/F3(1,.5,1/(dG*M*M)),1/(dG*M*M)/F1(1,.5)**3))
    lo = np.array(lo); res[k] = lo; print("      k = %d: " % k + ";  ".join("h = %.1f: F1 %.3f, F3 %.3f" % (lo[q,3],lo[q,1],lo[q,2]) for q in [np.argmin(abs(lo[:,3]-hh)) for hh in (.2,.5,.8,1.3,1.7,2.6,3.4)]))
print("3. application, q = 1")
A = np.sqrt(pi)/2
for n,a,b in (("10",6.336,94.6),("one field",5.835,180.6)):
    print("   %-9s F1 = %.3f;  F3 at kappa = 0.025, 0.061, 0.08, 0.121, 0.16: %s" % (n,F1(A,a)," ".join("%.3f" % F3(A,a,k) for k in (.025,.0605,.08,.121,.16))))
    print("             crossover t times 1/3, 1, 3 at kappa = 0.08: %s;  z^6 coefficient of F3 / a^2 at kappa = 0.0605, 0.08: %.2f, %.2f = (b/a^2) ln(z0/z), ln = %.2f, %.2f" % (" ".join("%.3f" % F3(A,a,.08,tf=t) for t in (1/3,1,3)), D3(A,a,.0605)/a**2, D3(A,a,.08)/a**2, D3(A,a,.0605)/b, D3(A,a,.08)/b))
print("   10, q = 1/2 and 1/4 with the kappa of the note (0.0810, 0.0979): F3 = %.3f, %.3f" % (F3(.7451,3.921,.0810),F3(.6247,2.591,.0979)))
print("   F5: the gap family with a and kappa of C put in, k = 4, 7, 10:")
for n,a in (("10",6.336),("one field",5.835)):
    for k in res: lo = res[k]; print("      %-9s k = %-2d kappa = 0.025, 0.061, 0.08, 0.121, 0.16: %s" % (n,k," ".join("%.3f" % (F1(A,a)*lo[np.argmin(abs(lo[:,3]-q*A*A/F1(A,a)**3)),1]) for q in (.025,.0605,.08,.121,.16))))
def F4(A,a,D,kap):
    R0 = 3*a/A**3; sl = 3*(D-2*a*a)/A**3
    if sl <= 0: return np.nan
    f = lambda R: 2/3*(R0-R)*((R0-R)/(3*kap*R**(4/3)))**1.5-sl; return brentq(f,R0*1e-6,R0*(1-1e-12))**(-1/3)
print("   F4 for one field with b corrected from 51.6 to 180.6, zb = 1.122 z, kappa = 0.0605:")
for z0 in (.5,.75,1.,1.5,2.): zb = (3*5.835)**(-1/3)*2**(1/6); print("      z0 = %.2f: D/a^2 = %.2f -> %.2f, F4 = %.3f -> %.3f" % (z0,51.6*np.log(z0/zb)/5.835**2,180.6*np.log(z0/zb)/5.835**2,F4(A,5.835,51.6*np.log(z0/zb),.0605),F4(A,5.835,180.6*np.log(z0/zb),.0605)))
print("   F4 for the 10, b = 94.6, z0 = 1, 1.5, 2: %s (note: 0.38, 0.49, 0.52);  smallest z0 with D > 2 a^2: 10 %.2f, one field %.2f -> %.2f" % (" ".join("%.3f" % F4(A,6.336,94.6*np.log(z0/((3*6.336)**(-1/3)*2**(1/6))),.0605) for z0 in (1,1.5,2)), (3*6.336)**(-1/3)*2**(1/6)*np.exp(2*6.336**2/94.6), zb*np.exp(2*5.835**2/51.6), zb*np.exp(2*5.835**2/180.6)))
aN = 4.9348*(1.1824+3*(2.1689-1.1824)/4); print("   SU(5) -> SU(4): b/a^2 = %.2f (note 1.07) -> %.2f with c_A + 2 |Gamma| = 15 added" % (21.5*4.5/aN**2, 21.5*19.5/aN**2))
print("   direct estimate on the cone, C = 2 <1/max(r,r')>, density r^(k+2) exp(-r^3/6 pi), k = 0, 1, 2: %s (note: 0.753, 0.668, 0.613)" % " ".join("%.3f" % float(4*mp.quad(lambda x: x**((k+3)/mp.mpf(3)-1)*mp.e**(-x)*mp.gammainc((k+3)/mp.mpf(3),0,x)*x**(-mp.mpf(1)/3),[0,1,5,40])/mp.gamma((k+3)/mp.mpf(3))**2/(6*mp.pi)**(mp.mpf(1)/3)) for k in (0,1,2)))
lo5 = min(F1(A,6.336)*res[k][np.argmin(abs(res[k][:,3]-.025*A*A/F1(A,6.336)**3)),1] for k in res)
print("   range for the 10 from the two-ended forms: lowest F3(0.025) x 0.76 = %.2f, F5 = %.2f;  highest F3(0.16) x 1.24 = %.2f;  centre F3(0.08) = %.2f, F5 at 0.08 = 0.41-0.44" % (F3(A,6.336,.025)*.76,lo5,F3(A,6.336,.16)*1.24,F3(A,6.336,.08)))
print("4. section E: F1 and F3 along the type IIA family, a = 6.336 (e/2)^1.5, kappa' = 2 kappa/e")
for e,Fd in ((.02,.9992),(.1,.1944/(A*np.sqrt(.05))),(.2,.2603/(A*np.sqrt(.1))),(1/3,.2918/(A*np.sqrt(1/6)))):
    B = A*np.sqrt(e/2)*Fd; a = 6.336*(e/2)**1.5; print("   e = %.3f: F1 %.3f, F3 %.3f;  L0/(2 pi R11) = e = %.3f (the eleventh circle is large only for e << 1)" % (e,F1(B,a),F3(B,a,2*.0605/e),e))
