# Formula (6.7), densities from Foscolo-Haskins Table 2, spherical means
import sympy as sp, numpy as np
s,t,u,g=sp.symbols('s t u g',positive=True)
ker=(u-u**6/s**5)/5                       # u^6 G_s(u)
for nm,dens,atom in (('density 6t^3/s^2+6s, atom 3t^2',6*t**3/s**2+6*s,3*t**2),('the density printed in the paper, (6t^3/s^2+6s)/5, atom 3t^2/5',(6*t**3/s**2+6*s)/5,3*t**2/5)):
    I=sp.simplify(sp.integrate(sp.expand(ker*dens),(s,u,t))+ker.subs(s,t)*atom); print(nm,': combination =',sp.factor(I),'  target t^3-u^3')
tot=sp.simplify(sp.integrate((6*t**3/s**2+6*s)*s**2/14,(s,0,t))+3*t**2*t**2/14); print('sum of g0K^3 s^2/14 over the combination =',tot,'* g0K^3  (paper: 3/4 t^4)')
al=sp.symbols('alpha'); print('Lap rho^-4 in dimension 7: coefficient',(al*(al+5)).subs(al,-4))
ms=8.72345878052147
for nm,th in (('S3xS3 homogeneous 10 pi/(27 sqrt3)',10*np.pi/(27*3**.5)),('S3xS3 inhomogeneous (Table 2)',.5929),('S6 inhomogeneous (Table 2)',.5752),('sine-cone / conifold 16/27',16/27),('1-1.0e-7',1-1e-7),('1-2.9e-7',1-2.9e-7)): print('%-40s theta=%.7f  m*theta^(1/7)=%.7f'%(nm,th,ms*th**(1/7)))
