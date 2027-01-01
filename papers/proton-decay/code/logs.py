# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# Check of the coefficient of z^6 ln(1/z): normalisation, graviton exchange, matrix element, which colour structures reach the 10.
# Units l = 1/M11 = 1, g^2 = 2 (2 pi)^4, kappa^2 = (2 pi)^8/2 (L = R/(2 kappa^2)), K = s^2 in the forward direction.
import mpmath as mp, numpy as np
mp.mp.dps = 30; G = mp.gamma; pi = mp.pi
print("1. two-loop vacuum integrals in D = 7: coefficient of ln(Lambda^2), times (4 pi)^7/pi")
def loop(a,b,D=7): d = mp.mpf(D)/2; return G(d-a)*G(d-b)*G(a+b-d)/(G(a)*G(b)*G(D-a-b))/(4*pi)**d
last = 2*pi**mp.mpf(3.5)/G(3.5)/(2*pi)**7/2
c7 = loop(3,1)*last; n7 = loop(2,2)*last
print("   planar (3,3,1): %s = 1/10;  non-planar (3,2,2): %s = 1/15" % (mp.nstr(c7*(4*pi)**7/pi,12), mp.nstr(n7*(4*pi)**7/pi,12)))
g2 = 2*(2*pi)**4; k2 = (2*pi)**8/2
print("2. signs and factors, all relative to the tree  A = -4 g^2 K sum Tr(T1T2T3T4)/(st),  Tr T T = 1/2")
print("   forward limit: -4 g^2 K (-1/2 f23e f41e)/(s t) = 2 g^2 (s/t) Q1 Q2: negative for equal charges = repulsion, as in QED")
# SU(2), legs 1,2 = W+ in, 3,4 = W+ out
sp = np.array([[0,1],[0,0]])/np.sqrt(2); sm = sp.T; tr = lambda *m: np.trace(np.linalg.multi_dot(m)).real
print("   check with SU(2): Tr(1234)+Tr(1432)-Tr(1324)-Tr(1423) = %.3f (must be -1/2 for Q1 Q2 = 1)" % (tr(sp,sp,sm,sm)+tr(sp,sm,sm,sp)-tr(sp,sm,sp,sm)-tr(sp,sm,sp,sm)))
two = 80*g2**3*c7
print("   two loops:       + 80 g^6 c7 K (cA SA + cB SB) ln(Lambda^2/p^2)          80 g^6 c7 = %s pi^6" % mp.nstr(two/pi**6,10))
grav = k2/(4*pi**2)
print("   one graviton:    + kappa^2 K |Gamma| d12 d34 int d^4q/(2 pi)^4 1/(q^2-s) + .. = + kappa^2/(4 pi^2) |Gamma| K SA ln(Lambda^2/p^2)    kappa^2/(4 pi^2) = %s pi^6" % mp.nstr(grav/pi**6,10))
print("   => graviton = +%s |Gamma| SA in units where two loops give cA SA + cB SB, cA = |Gamma|  (the note and eq. 6.8: -1)" % mp.nstr(grav/two,10))
print("   eq. 6.8 in the same units: coefficient kappa^2/(32 pi^2) against g^6/(2^13 pi^6): %s (size 1), sign opposite" % mp.nstr(k2/(32*pi**2)/(g2**3/(2**13*pi**6)),10))
print("3. second determination of sign and factor: heterotic tree amplitude with currents of level 1")
def cbeta(a,ab,b,bb): return pi*G(1+a)*G(1+b)*G(-ab-bb-1)/(G(-ab)*G(-bb)*G(a+b+2))         # int d^2z z^a zb^ab (1-z)^b (1-zb)^bb
e = mp.mpf(10)**-8; x, y = 1.3*e, .7*e; w = -x-y                                          # x = -alpha' s/4, y = -alpha' t/4
Z1 = cbeta(x-1,x-1,y-1,y-1); ZD = -cbeta(x-2,x-1,y,y-1)                                  # PT(1234) PTbar(1234);  1/(z12^2 z34^2) PTbar(1234), PT = 1/(z(z-1)) at z4 -> infinity
r1 = -Z1/w*(x*y); rD = ZD/w*x
print("   amplitude ~ Tr(1234) * %s/(x y) + Tr(12)Tr(34) * %s/x" % (mp.nstr(r1/pi,8), mp.nstr(rD/pi,8)))
# tree: -g^2 K Tr~(1234)/(st) with Tr~ T~T~ = 1, x y = alpha'^2 st/16; double trace: -g^2 K (alpha'^2/16)(rD/r1)(-4/(alpha' s)) d12 d34 = (rD/r1)(g^2 alpha'/4) K d12 d34/s
print("   => double trace = %s * (g^2 alpha'/4) K d12 d34/(-s);  with g^2 = 4 kappa^2/alpha' (Polchinski II): + kappa^2 K d12 d34/(-s), as used in 2" % mp.nstr(-rD/r1,8))
print("4. third determination: M-theory on K3 = heterotic string on T^3.  D^2(Tr F^2)^2 has no corrections beyond two loops (Berkovits-Green-Russo-Vanhove), cut off at l_het ~ l^3 V^(-1/2)")
print("   cA ln(1/(p l_het)) = cA ln(1/(p l)) + 2 cA ln(V^(1/4)/l);  M-theory: cA ln(1/(p l)) + c_grav ln(V^(1/4)/l)   =>  c_grav = 2 cA = 2 |Gamma|, same sign")
print("5. matrix element: type IIA disc amplitude, own integration (variable v, x = 1/(1+exp(v)), v = sinh-type map)")
mp.mp.dps = 25
def F(a,x): return mp.hyp2f1(a,1-a,1,x)
def lnd(a): return 2*mp.psi(0,1)-mp.psi(0,a)-mp.psi(0,1-a)
def I(th):                                            # I = int_0^1 dx/(x(1-x)) prod sqrt(sin(pi a)/(F(x)F(1-x))) = 2 int_0^inf dv (symmetric in v)
    P = mp.fprod([mp.sin(pi*a) for a in th]); ld = [lnd(a) for a in th]
    def f(v):
        x = 1/(1+mp.e**v); p = mp.mpf(1)
        for a,l in zip(th,ld):
            one = F(a,1-x) if v < 30 else mp.sin(pi*a)/pi*(mp.log(1/x)+l)
            p *= F(a,x)*one
        return mp.sqrt(P/p)
    a = mp.quad(f,[0,2,6,15,30,60]); b = mp.quad(lambda s: f(60/s**2)*120/s**3 if s > 0 else 0,[0,.1,.4,1]); return 2*(a+b)
def lead(q): return 2*pi**1.5*mp.quad(lambda u: 2*u/mp.sqrt((u*u+1)*(u*u+1/mp.mpf(q))*(u*u+1/(1+mp.mpf(q)))),[0,1,10,100,mp.inf])
fac = {}
for q in (1.,.5,.25):
    es = [mp.mpf(j)/80 for j in (1,2,3,4,5,6,7)]; L = lead(q); pw = (0,2,3,4,5,6,7); M = mp.matrix(7,7); r = mp.matrix(7,1)
    for i,e in enumerate(es):
        r[i] = I([1-e,1-q*e,(1+q)*e])/(L*mp.sqrt(e))
        for j,p in enumerate(pw): M[i,j] = e**p
    c = mp.lu_solve(M,r); fac[q] = c[2]*pi**2/mp.zeta(3)
    print("   q = %.2f: constant %s, c2 = %s, c3 = %s   c3 pi^2/zeta(3) = %s" % (q, mp.nstr(c[0],10), mp.nstr(-c[1],7), mp.nstr(c[2],6), mp.nstr(fac[q],7)))
print("   conversion: zeta(3) alpha'^3 -> -10 g^4 c7 cB ln(Lambda^2/p^2), e = 2 alpha' mu, ln(Lambda^2/p^2) = 2 ln(1/z): factor 8*10*2*g^4 c7/zeta(3) = %s, pi^2/zeta(3) = %s" % (mp.nstr(160*g2**2*c7/mp.zeta(3),8), mp.nstr(pi**2/mp.zeta(3),8)))
print("6. which colour structure reaches the four-field coupling of the 10: SO(10) double trace and single trace on antisymmetric 5x5 fields")
rng = np.random.default_rng(1)
def lam(): a = rng.normal(size=(5,5))+1j*rng.normal(size=(5,5)); return a-a.T
Z = np.zeros((5,5)); up = lambda m: np.block([[Z,m],[Z,Z]]); dn = lambda m: np.block([[Z,Z],[m.conj().T,Z]])      # vector of SO(10) = 5 + 5bar
rows = []; A = []; B = []
for _ in range(8):
    a,b,c,d = lam(),lam(),lam(),lam(); H = lambda m: m.conj().T; T = lambda *m: np.trace(np.linalg.multi_dot(m)) if len(m) > 1 else np.trace(m[0])
    rows.append([T(H(a),b,H(c),d)+T(H(a),d,H(c),b), T(H(a),b)*T(H(c),d)+T(H(a),d)*T(H(c),b)])
    u,v,x_,y_ = dn(a),up(b),dn(c),up(d); tt = lambda *m: np.trace(np.linalg.multi_dot(m))
    A.append(tt(u,v)*tt(x_,y_)+tt(u,y_)*tt(x_,v)+tt(u,x_)*tt(v,y_)); B.append(sum(tt(*p) for p in ((u,v,x_,y_),(u,y_,x_,v),(u,v,y_,x_),(u,x_,y_,v),(u,x_,v,y_),(u,y_,v,x_))))
for nm,z in (("double trace",A),("single trace",B)): s = np.linalg.lstsq(np.array(rows),np.array(z),rcond=None); print("   %s = %.6f T1 + %.6f T2, residual %.0e" % (nm, s[0][0].real, s[0][1].real, abs(np.array(rows)@s[0]-np.array(z)).max()))
print("   so the double-trace terms, and with them the graviton, do not enter c1 of the 10; for one charged field (SU(2)) SB = -SA and they do enter")
print("7. coefficient b of z^6 ln(1/z)")
a10 = {1.:6.336,.5:3.921,.25:2.591}; a1 = {1.:5.835,.5:None,.25:None}
for q in fac:
    print("   q = %.2f   10: 2 x 2.2 -> %s     one field: note 2.4 -> %s;   corrected 2.4 + 2 + 2*2 = 8.4 -> %s" % (q, mp.nstr(4.4*fac[q],5), mp.nstr(2.4*fac[q],5), mp.nstr(8.4*fac[q],5)))
print("   b/a^2 at q = 1: 10 %.2f, one field %.2f (note 1.52)" % (4.4*fac[1.]/6.336**2, 8.4*fac[1.]/5.835**2))
