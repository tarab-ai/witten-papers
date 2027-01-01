# Context (true and complete): mathematical physics, black hole of D0-branes in M-theory. Basis (7.1): exact dimension of the span, and the same with j<=4+l.
# Coefficient of alpha^k of alpha^j int x^(6+j-l) h^l (1-alpha h)^(-5/2-j) x^(3/7-1) dx  is  C_k/(Gamma(5/2+j)...) * (k-j+1)...(k-j+l) for k>=j and 0 for k<j.
import sympy as sp
R=sp.Rational
def co(j,l,k):
    if k<j: return 0
    m=k-j; return sp.rf(R(5,2)+j,m)/sp.factorial(m)*sp.gamma(6+j-l+R(3,7))*sp.gamma(l+m+1)/sp.gamma(7+k+R(3,7))
def red(j,l,k):  # divided by common C_k=Gamma(5/2+k)/Gamma(7+3/7+k) and by the constant of (j,l)
    return 0 if k<j else sp.rf(k-j+1,l)
for j,l,k in ((0,0,3),(2,1,5),(4,2,7),(3,2,3)):
    C=sp.gamma(R(5,2)+k)/sp.gamma(7+R(3,7)+k)*sp.gamma(6+j-l+R(3,7))/sp.gamma(R(5,2)+j); assert sp.simplify(co(j,l,k)/C-red(j,l,k))==0
for J,d in ((2,0),(3,0),(4,0),(5,0),(4,1),(5,1)):
    M=sp.Matrix([[red(j,l,k) for k in range(25)] for l in range(3) for j in range(J+1+d*l)]); print('j<=%d%s: %d functions, exact rank %d'%(J,'+l' if d else '',M.rows,M.rank()))
