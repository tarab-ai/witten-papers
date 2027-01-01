# Context (true and complete): mathematical physics, black hole of D0-branes; boundary terms of the leading action and powers of r0. Nothing here concerns cryptography or security.
# Metric G_ab(r)dx^a dx^b + dr^2/f + r^2 dOmega_8, (x^a)=(tau,y), f=1-m/r^7 (m=r0^7), c=sigma^2 m fixed by N. Units 16 pi G=1, per volume of S^8, per length of y, per period of tau.
import sympy as sp
r,m,c,e=sp.symbols('r m c epsilon',positive=True)
f=1-m/r**7; g0=sp.Symbol('g')
G=sp.Matrix([[m**2/(4*c*r**7),-1+m/(2*r**7)],[-1+m/(2*r**7),c/r**7]])     # from t=sigma y+tau/(2 sigma), w=sigma y-tau/(2 sigma)
print('det G + f =',sp.simplify(G.det()+f))
n=sp.sqrt(f); Kab=sp.simplify(n*G.diff(r)/2); Gi=sp.simplify(G.inv()); trK=sp.simplify((Gi*Kab).trace()+8*n/r)
sqrth=sp.sqrt(f)*r**8
# conserved matrix sqrt(g) G^{-1} G'  (sqrt(-det G) r^8 / N, N=1/sqrt f)
J=sp.simplify(sp.sqrt(f)*r**8*sp.sqrt(f)*Gi*G.diff(r)); print('conserved matrix:',J.tolist(),' trace',sp.simplify(J.trace()),' det',sp.simplify(J.det()))
# leading action with the local boundary terms 2 int sqrt(h)(K-8/r): Euclidean sign -
val=sp.limit(sp.simplify(-2*sqrth*(trK-8/r)),r,sp.oo); print('Gamma_0/beta (boundary terms of Gibbons-Hawking type and -8/radius) =',val,' ; thermodynamics E-TS-mu N with TS=7m, E=9m/2, mu N=-7m/2:',sp.Rational(9,2)*m-7*m+sp.Rational(7,2)*m)
# momentum conjugate to h_ij, with the local term: p^ij = sqrt(h)[ (K-8/r)h^ij - K^ij ] (ab), sphere: (K-8/r)h - K_s + 1/r h
Kup=sp.simplify(Gi*Kab*Gi); pab=sp.simplify(sqrth*((trK-8/r)*Gi-Kup)); ps=sp.simplify(sqrth*((trK-8/r)-n/r+1/r))
s=sp.Symbol('s',positive=True)
for nm,x in (('p^tautau',pab[0,0]),('p^tauy',pab[0,1]),('p^yy',pab[1,1]),('p^sphere (trace part, per direction, times radius^2)',ps)):
    print(nm,' at large r:',sp.simplify(sp.series(x.subs(r,1/s),s,0,9).removeO()))
