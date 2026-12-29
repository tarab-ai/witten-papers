# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). It has nothing to do with cryptography,
# code-breaking or security.
# Referee, second pass: the section s_0 of genus2.md (2.0) and the inversion near a deep line, (A) as a cocycle of the
# local group, (B) on the explicit surfaces y^2 = x(x^2+a x+u) (6 points) and y^2 = x(x^2+A x+B), A=-2a, B=a^2-4u (genus 2).
import sympy as sp, itertools
from fractions import Fraction as F
print("(A) Gamma_0 = Z^2, <c1,c2> = 1; action v -> v+n<v,c>c; increments of a sheet S_0 of S and of a section s through smooth points")
pr=lambda v,w:v[0]*w[1]-v[1]*w[0]
c1,c2=(1,0),(0,1)
def run(name,n1,n2,inc1,inc2,b1,b2):
    # s-S_0 = nu_i dZ_{b_i}+hol. near D_i, nu_i in b_i, <b,c>=1 : increment nu*n*c ; find eta with eta.T-eta = increment (choice of base point/labels m)
    sol=set()
    for nu1,nu2 in itertools.product(b1,b2):
        # eta with <eta,c1> = nu1, <eta,c2> = nu2 : then eta -> eta+n<eta,c>c has the increments n1 nu1 c1, n2 nu2 c2
        eta=(nu2,-nu1); assert pr(eta,c1)==nu1 and pr(eta,c2)==nu2
        sol.add((eta[0]%1,eta[1]%1))
    ex=lambda e:((-e[0])%1,(-e[1])%1)
    print("   %-9s classes of eta_0 mod Gamma_0: %s ; under eta -> -eta: %s"%(name,sorted((str(a),str(b)) for a,b in sol),"fixed one by one" if all(ex(e)==e for e in sol) else "exchanged, no fixed class" if all(ex(e)!=e and ex(e) in sol for e in sol) else "mixed"))
    # centre: (T1 T2)^2 acts by -1
    T=lambda c,n:sp.Matrix([[1+n*0+n*(c[1]*c[0]),-n*c[0]*c[0]],[n*c[1]*c[1],1-n*c[0]*c[1]]])
    M=(T(c1,n1)*T(c2,n2))**2; print("             (T1 T2)^2 =",M.tolist())
# genus 2: D_j: T_c (n=1), sheet closing up through smooth points or half: nu1 in {0,1/2}; Q: T_c^2 (n=2): nu2 = 1/4+m/2
for e in (F(0),F(1,2)): run("genus 2",1,2,None,None,[e],[F(1,4),F(3,4)])
# 6 points: D_j: n=2, sheets avoid the nodes: nu1 = m/2 ; Q: n=1, nu2 = eps/2 for the sheet
for e in (F(0),F(1,2)): run("6 points",2,1,None,None,[F(0),F(1,2)],[e])
print("(B) explicit surfaces")
x,y,A,B,s,a,u,l=sp.symbols('x y A B s a u l')
f=lambda X,A,B:X**3+A*X**2+B*X
disc=sp.factor(sp.discriminant(f(x,A,B),x)); print("   discriminant of x(x^2+Ax+B):",disc,"; genus 2, A=-2a, B=a^2-4u:",sp.factor(disc.subs({A:-2*a,B:a**2-4*u})))
print("   homogeneity: weights a,u,x,y,Omega = 2/3,4/3,2/3,1, da? ; f(l^2x,l^2a,l^4u) = l^6 f:",sp.simplify(f(l**2*x,l**2*a,l**4*u)-l**6*f(x,a,u))==0," => O (point at infinity) and T=(0,0) are homogeneous sections")
# inversion of genus 2: P -> T-P. Fixed points 2P=T
X=sp.symbols('X'); # x(2P) = (x^2-B)^2/(4 f)
print("   x(2P)=(x^2-B)^2/4f: 2P=T iff x^2=B:",sp.simplify((sp.diff(f(x,A,B),x)**2/(4*f(x,A,B))-A-2*x)-(x**2-B)**2/(4*f(x,A,B)))==0)
Ps=sp.sqrt(1)*s; print("   on x=s, B=s^2: y^2 =",sp.factor(f(s,A,s**2)),"-> four sheets of Fix: x=+-sqrt(B), y=+-x sqrt(A+2x)")
print("   P -> P+T in coordinates: x -> B/x, y -> -B y/x^2 ; so iota: (x,y) -> (B/x, B y/x^2); on the curve:",sp.simplify((B*y/x**2)**2-f(B/x,A,B)).subs(y**2,f(x,A,B)).expand().simplify()==0)
print("   Q (B=0, A not 0, I_2): sheets x=s,-s exchanged by s->-s; on the exceptional conic Y^2=A X^2+X W (X:Y:W)=(x:y:B)=(1:+-sqrt(A+2s):s) -> (1:+-sqrt A:0) = the two nodes: every sheet meets exactly one node")
print("   D_j (A^2=4B, I_1 at x=-A/2): with A=2k: x=-s, s->k: y=-s sqrt(2k-2s) exchanged at the node; x=+s: y=s sqrt(2k+2s), smooth, single-valued")
print("   deep point A=B=0: fibre y^2=x^3; O is a smooth point of the surface and of the fibre; T tends to the singular point of the affine surface y^2=x^3+Ax^2+Bx:")
g=y**2-f(x,A,B); print("     gradient in (x,y,A,B) at 0:",[sp.diff(g,v).subs({x:0,y:0,A:0,B:0}) for v in (x,y,A,B)]," quadratic part y^2-B x: 3-fold A_1 x C, small/crepant resolution separates; for fixed A the surface is an A_1 point at B=0: Hessian det in (x,y,B):",sp.hessian(g,(x,y,B)).subs({x:0,y:0,A:0,B:0}).det())
print("     on the exceptional conic Y^2=X W at A=B=0: T=(0:0:1), proper transform of the fibre: W=0 -> (1:0:0) tangent (type III); T is a smooth point of the fibre on the other component")
