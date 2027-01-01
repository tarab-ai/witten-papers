# Context (true and complete): pure mathematics and mathematical physics.
# Factor between the radial integrals I8, I12 and a1, a2, derived from zero (Section 5 of the paper).
# Effective action (Euclidean) Gamma = -1/2 sum_{n!=0} int ds/s (4 pi s)^(-11/2) exp(-n^2 l^2 K^2/4s) Str exp(-s(E-8cT)); delta F = Gamma/beta on the uncorrected background.
import sympy as sp
z=sp.zeta; pi=sp.pi; G=sp.gamma; R=sp.Rational
T,lam,N,ls,I8,I12,U=sp.symbols('T lambda N l_s I8 I12 U0',positive=True)
# --- string units
g=4*pi**2*ls**3*lam/N                              # g_YM^2 = g/(4 pi^2 ls^3), lambda = g_YM^2 N
ell=2*pi*g*ls                                      # circle
c=4*z(2)*g**2*(ls**2/4)**3                         # one-loop IIA R^4 coefficient; equivalently fixed by the quotient 1/2 (see below)
X8 =-z(3)*G(R(3,2))*4**R(3,2)/(4*pi)**R(11,2)      # times L8 |K|^-3 l^-3 ; s^4 term
X12=-z(5)*8*c*G(R(5,2))*4**R(5,2)/(4*pi)**R(11,2)  # times L12 |K|^-5 l^-5 ; s^3 term
print('string demands L12/L8 quotient =',sp.simplify((X8/(z(3)*ell**3*(ls**2/4)**3))/(X12/(z(5)*ell**5*(ls**2/4)**5))),'(tests in loop_test.out: 1/2)')
print('prefactor of the a1 density * 12288 pi^5/zeta(3) (Str E^4 = 24 L8):',sp.simplify(X8/24*12288*pi**5/z(3)))
# --- D0 background: 11d = Schwarzschild_10 x line, K = s (d_t+d_w), s^2 = d0 lam/(U0^7 ls^4) (decoupling), r0 = U0 ls^2
d0=sp.Integer(240)*pi**5
# d0 from the charge: H = 1+ 60 pi^3 g N ls^7/r^7
assert sp.simplify(60*pi**3*g*N*ls**7/(U*ls**2)**7-d0*lam/(U**7*ls**4))==0
s=sp.sqrt(d0*lam/(U**7*ls**4)); r0=U*ls**2; vol8=2*pi**R(9,2)/G(R(9,2))
F1=sp.simplify(ell*vol8*X8*s**-3*r0*I8/ell**3/N**2); F2=sp.simplify(ell*vol8*X12*s**-5*r0**-3*I12/ell**5/N**2)
print('F1/N^2 =',F1); print('F2/N^2 =',F2)
Usol=(4*pi*T*sp.sqrt(d0*lam)/7)**R(2,5)            # 4 pi T = h'(r0)/sqrt(H(r0)) = 7/(r0 s)
# a0 from S = Area/4G in 11d: 16 pi G11 = (2 pi)^8 g^3 ls^9 ; horizon area = l * sqrt(H) r0^8 vol8
S=ell*s*r0**8*vol8*4*pi/((2*pi)**8*g**3*ls**9); S=sp.simplify(S.subs(U,Usol)/N**2); a0=sp.N((S/T**R(9,5)*R(9,14)).subs(lam,1)); print('S/N^2 =',sp.powsimp(S),'  a0 =',a0)
def coef(F,p,I): x=sp.simplify(F.subs(U,Usol)); return sp.N(((1-p)*x/T**p/I).subs({lam:1,T:1}),15),sp.simplify(sp.log(x.subs({T:2*T})/x)/sp.log(2)),sp.simplify(sp.log(x.subs({lam:2*lam})/x)/sp.log(2))
k1=coef(F1,R(23,5),I8);k2=coef(F2,R(29,5),I12)
print('a1 = %s * I8 , powers of T, lambda:'%k1[0],sp.nsimplify(sp.N(k1[1])),sp.nsimplify(sp.N(k1[2]),rational=True)); print('a2 = %s * I12 , powers of T, lambda:'%k2[0],sp.N(k2[1]),sp.N(k2[2]))
Q=-sp.Rational(1633622445,512); i8=Q/24/(7*(R(5,2)-R(1,7))); print('I8 from the known Q =',sp.N(i8),'  a1 =',k1[0]*sp.N(i8))
for I in (2722172.41,2722072.83,2722547.6): print('I12 = %.2f -> a2 = %.5f'%(I,k2[0]*I))
