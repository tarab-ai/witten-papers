# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles. It has nothing to do with cryptography, code-breaking or security.
# Checks of identities used in genus2-metric.md.
import numpy as np, mpmath as mp
np.random.seed(1)
# 1. fibre energy of the potential of the exact model: v = h-lam h'^2/2 (lam = (V0^-1)^{11}), V = V0-h''.e11.
#    E = int_fibre v * sum_{i=0}^{n} w_sf^i w_mod^{n-i} must vanish (n = 1: W_a, n = 3: M). x_sf = x-V0^{-1}e_1 h'.
def energy(n,V0,co):
    N=4096; x=np.arange(N)/N
    h=sum(c*np.cos(2*np.pi*(k+1)*x) for k,c in enumerate(co)); h1=sum(-2*np.pi*(k+1)*c*np.sin(2*np.pi*(k+1)*x) for k,c in enumerate(co))
    h2=sum(-(2*np.pi*(k+1))**2*c*np.cos(2*np.pi*(k+1)*x) for k,c in enumerate(co))
    Vi=np.linalg.inv(V0); 
    # potentials by Legendre transform, directly: K = F-x.y, y = dF/dx, F = -x.V0.x/2 + h(x_1), at x = (x,0,..)
    X=np.zeros((N,n)); X[:,0]=x; Y=-X@V0; Y[:,0]+=h1; XS=-Y@Vi
    Km=-0.5*np.einsum('ij,jk,ik->i',X,V0,X)+h-np.einsum('ij,ij->i',X,Y); Ks=0.5*np.einsum('ij,jk,ik->i',XS,V0,XS)
    v=Km-Ks; assert abs(v-(h-0.5*Vi[0,0]*h1**2)).max()<1e-9
    # on the fibre w_mod = sum dx_j dpsi_j, w_sf = sum dxs_j dpsi_j ; w_sf^i w_mod^{n-i} = coefficient of mixed discriminant
    tot=np.zeros(N); J=np.array([np.eye(n)-np.outer(Vi[:,0],np.eye(n)[0])*q for q in h2])
    # det(s J+ I) = sum_i C(n,i) s^i D(J^i,I^{n-i});  w_sf^i w_mod^{n-i} = n! D(J^i,I^{n-i})
    S=np.arange(1,n+2); M=np.vander(S,n+1,increasing=True)
    D=np.linalg.solve(M,np.array([np.linalg.det(s*J+np.eye(n)) for s in S]))
    from math import comb,factorial
    for i in range(n+1): tot+=D[i]/comb(n,i)*factorial(n)
    return (v*tot).mean(), abs(v*tot).max(), (1-Vi[0,0]*h2).min()
for n in (1,3):
    A=np.random.randn(n,n); V0=A@A.T+3*np.eye(n)
    print("1. n =",n," energy %.1e  (size of the integrand %.2f, min V/V0 %.2f)"%energy(n,V0,[.03,.011,-.004]))
# 2. W_a, genus 2: Z_c = int sqrt(z^4+a z^2+u) dz ; W = d_aZ_1 d_uZ_2-d_aZ_2 d_uZ_1 is constant (so d_aZ_c is not a multiple of d_uZ_c)
def per(a,u):
    r1=mp.sqrt((-a+mp.sqrt(a*a-4*u))/2); r2=mp.sqrt((-a-mp.sqrt(a*a-4*u))/2)
    def I(p,q,g):  # integral of g/sqrt(prod(z-r)) from p to q, z = mid+half*sin
        oth=[r for r in (r1,-r1,r2,-r2) if abs(r-p)>1e-12 and abs(r-q)>1e-12]
        m=(p+q)/2; h=(q-p)/2
        def f(t):
            z=m+h*mp.sin(t); s=1
            for r in oth: s*=mp.sqrt((z-r)/(m-r))
            return g(z)/s
        c=1
        for r in oth: c*=mp.sqrt(m-r)
        return mp.quad(f,[-mp.pi/2,0,mp.pi/2])/c/1j
    o=lambda z:mp.mpf(1)/2; s=lambda z:z*z/2
    return [(I(p,q,s),I(p,q,o)) for p,q in ((r2,r1),(-r1,r1))]   # |r1| < |r2|
for a,u in ((1,.1),(1.3,.2),(2,.5),(.8,.12)):
    (A1,U1),(A2,U2)=per(mp.mpf(a),mp.mpf(u)); print("2. (a,u) =",(a,u)," |W| =",mp.nstr(abs(A1*U2-A2*U1),12))
# 3. powers of eps = Z_2^{-1/3}: Z_g = Z_2 G(a Z_2^{-2/3},u Z_2^{-4/3})
import sympy as sp
e,a,u=sp.symbols('e a u',positive=True); Z2=sp.Symbol('Z2',positive=True); g=sp.symbols('g:4:4')
G=lambda p,q:sum(sp.Symbol('g%d%d'%(i,j))*p**i*q**j for i in range(4) for j in range(4-i))
Zg=Z2*G(a*Z2**sp.Rational(-2,3),u*Z2**sp.Rational(-4,3)); s=lambda x:sp.series(sp.expand(sp.powsimp(sp.expand(x.subs(Z2,e**-3)),force=True)),e,0,2)
print("3. d_{Z_2}Z =",s(sp.diff(Zg,Z2)),"|  eps d_aZ =",s(e*sp.diff(Zg,a)),"|  d_uZ =",s(sp.diff(Zg,u)))
