# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# The zeta(5) D^4R^4 term of type IIA at tree level from one winding loop of 11d supergravity with the 11d R^4 term inserted once.
# Amplitudes as multiples of kappa11^2 * K, K = s t u M_tree. Lengths in the string metric: R11 = g sqrt(a'), 2 kappa11^2 = (2 pi)^8 g^3 a'^(9/2).
import sympy as sp
g,al,t=sp.symbols('g alpha t',positive=True); s1,s2,x=sp.symbols('s1 s2 x'); pi=sp.pi; z=sp.zeta
kap2=(2*pi)**8*g**3*al**sp.Rational(9,2)/2; ell=2*pi*g*sp.sqrt(al)
def loop(n):   # sum over windings w != 0 of int d^11 l/(2 pi)^11 1/l^(2n), zero external momentum
    a=sp.Rational(11,2)-n
    return sp.gamma(a)*(4/ell**2)**a*2*z(2*a)/(sp.factorial(n-1)*(4*pi)**sp.Rational(11,2))
# string theory: 1/(stu) * exp( sum 2 zeta(2k+1)/(2k+1) (s^(2k+1)+t^(2k+1)+u^(2k+1)) ), s+t+u=0, units a'/4
u=-s1-s2; stu=s1*s2*u; p=lambda k:s1**k+s2**k+u**k
S3=sp.factor(2*z(3)/3*p(3)/stu); S5=sp.factor(2*z(5)/5*p(5)/stu); sig2=p(2)
print('string: R^4 :',S3,'   D^4R^4 / sigma2 :',sp.simplify(S5/sig2))
# 1. three boxes -> R^4 at tree level
r=sp.simplify(3*kap2*loop(4)/(S3*(al/4)**3)); print('R^4 from three boxes / string value =',r)
# 2. triangle: 11d R^4 coefficient c = one-loop IIA value 4 zeta(2) g^2 (a'/4)^3; two places for the insertion per channel
#    state sum: K*K -> s^4 K, 1/(s t' u') = -(1/t'+1/u')/s^2, two triangles times symmetry factor 1/2
c=4*z(2)*g**2*(al/4)**3
r=sp.simplify(2*kap2*c*loop(3)/(sp.simplify(S5/sig2)*(al/4)**5)); print('D^4R^4 from the triangle with one R^4 insertion / string value =',r)
