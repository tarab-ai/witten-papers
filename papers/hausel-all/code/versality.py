# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus >= 3). Nothing to do with cryptography, code-breaking or security.
# Plane quartic C (genus 3) with a hyperflex p. H^0(K^2) = conics (dimension 6). Vanishing orders at p of quadratic differentials.
# If the order n is missing, the coefficient a_{m-n} of the unfolding of a zero of order m > n+1 at p is not a free parameter.
print("Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus >= 3). Nothing to do with cryptography, code-breaking or security.")
import sympy as sp
x=sp.symbols('x'); O=14
def orders(F,name):
    # affine curve y = y(x) near p = (0,0), F(x,y) = 0 with F_y(0,0) != 0: solve for y as a power series
    y=sp.Integer(0)
    X,Yv=sp.symbols('X Yv')
    for n in range(1,O):
        c=sp.symbols('c'); e=sp.expand(F(x,y+c*x**n)); co=sp.Poly(e,x).coeff_monomial(x**n); y=y+sp.solve(co,c)[0]*x**n
    tr=lambda f:sum(sp.expand(f).coeff(x,k)*x**k for k in range(O))
    def ords(fs):
        M=sp.Matrix([[sp.expand(tr(f)).coeff(x,k) for k in range(O)] for f in fs]); return list(M.rref()[1])
    print(name,": orders at p of H^0(K):",ords([sp.Integer(1),x,y]),"; of H^0(K^2):",ords([sp.Integer(1),x,y,x*x,x*y,y*y]))
# tangent line y = 0. hyperflex: F = y*(cubic) + x^4 ; ordinary flex: x^3(x-1) ; ordinary point: x^2(x-1)(x+2)
cub=lambda X,Y:1+2*X-Y+3*X*Y+X**3-2*Y**3+Y**2
orders(lambda X,Y:sp.expand(Y*cub(X,Y)+X**4),"hyperflex   ")
orders(lambda X,Y:sp.expand(Y*cub(X,Y)+X**3*(X-1)),"flex        ")
orders(lambda X,Y:sp.expand(Y*cub(X,Y)+X**2*(X-1)*(X+2)),"general pt  ")
