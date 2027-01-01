# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Conversion of a radial density x^4 (c0+c1 x+c2 x^2) into a2 and of Q x^(5/2) into a1; used by ten/radial_final.py.
import math
from scipy.special import zeta
pi=math.pi; d0=240*pi**5; vol8=2*pi**4.5/math.gamma(4.5); r0=(4*pi/(7*d0**(1/3)))**.4
def a1(Q): return (1-23/5)*-zeta(3)/(12288*pi**5)*(d0/(2*pi)**2)**2*vol8/(2*pi)**2*(2/33)*Q*r0**11.5*d0**(1/3)
def a2(c):
    I=sum(ck/(7*(4+k)-14.5) for k,ck in enumerate(c))
    return (1-29/5)*-8*(pi**2/96)*zeta(5)*(4*pi)**-5.5*24*math.sqrt(pi)*(2*pi)**-5*2*pi*vol8*(d0/(2*pi)**2)**2*r0**14.5*I*d0**(1/3)
print('a1 from the known density: %.6f'%a1(-1633622445/512))
