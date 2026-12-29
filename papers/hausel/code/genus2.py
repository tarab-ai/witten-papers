# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles. It has nothing to do with cryptography, code-breaking or security.
# Checks (algebra, topology) of statements used in genus2.md.
import itertools, random, sympy as sp
from math import comb
random.seed(5)
# 1. Betti numbers of the parabolic moduli space (sphere, n points), from chambers in which there is no stable bundle
#    (then the higher fixed components give everything, b_0=1); rank of H_c^{2N}->H^{2N} = b_{2N}-b_{2N-2} (genus2.md, section 8).
def comps(n,a):
    out=[]
    for d in range(-n,n+1):
        for k in range(n+1):
            m=-2*d-2+k
            if m<0: continue
            for J in itertools.combinations(range(n),k):
                if d+sum(a)-2*sum(a[i] for i in J)>0: out.append(m)
    return out
for n in (4,5,6,7,8):
    N=n-3; full=set()
    for trial in range(4000 if n<7 else 400):
        big=random.random()<.7
        a=[random.uniform(0,.5) for _ in range(n)]
        if big: a=[random.uniform(0,.04) for _ in range(n)]; a[random.randrange(n)]=random.uniform(.3,.5)
        b=[0]*(N+1)
        for m in comps(n,a):
            for j in range(m+1): b[N-m+j]+=1
        if b[0]==1: full.add(tuple(b))
        if len(full) and trial>200: break
    b=sorted(full)[0]; assert len(full)==1
    print(f"1. n={n}: b_0,b_2,..,b_{2*N} = {b}; b_{2*N}-b_{2*N-2} = {b[-1]-b[-2]}; 2^(n-1)-n = {2**(n-1)-n}")
# 2. deep line: local lattice <c1,c2>, <c1,c2>=1, T_c(v)=v+<v,c>c.
S=sp.Matrix([[0,1],[-1,0]]); c1=sp.Matrix([1,0]); c2=sp.Matrix([0,1])
def T(c,k): return sp.Matrix.hstack(*[e+k*(e.T*S*c)[0]*c for e in (c1,c2)])
for k1,k2,name in ((1,2,"genus 2: line I_1, conic I_2"),(2,1,"6 points: line I_2, conic I_1")):
    A=T(c1,k1)*T(c2,k2); o=next(j for j in range(1,20) if A**j==sp.eye(2))
    print("2.",name,": monodromy at infinity has trace",A.trace(),", order",o,", square",list(A**2))
# 3. discriminants and weights of the two local families; weight of z is p with q -> t^2 q.
z,u,a,x=sp.symbols('z u a x')
print("3. disc(z^4+a z^2+u) =",sp.factor(sp.discriminant(z**4+a*z**2+u,z)),"; disc(x(x^2+a x+u)) =",sp.factor(sp.discriminant(x*(x**2+a*x+u),x)))
print("   isogenous family y^2=x(x^2-2a x+a^2-4u):",sp.factor(sp.discriminant(x*(x**2-2*a*x+a**2-4*u),x)))
p=sp.Rational(1,3); print("   genus 2: weights of a, u:",2*p,4*p,"; 6 points, x=z^2: weights",sp.Rational(2,3)*1,sp.Rational(4,3))
# 4. versality: L_xi(x dx^2) = (xi+2x xi')dx^2 for xi=x^k, k>=1: coefficient 1+2k, never 0; cokernel in x^{-1}C{x}: x^{-1}, x^0 (u and a).
print("4. 1+2k for k=1..6:",[1+2*k for k in range(1,7)])
# 5. powers of T in the scaled coordinates near a deep line: G=T*Ghat(a T^(-2/3),u T^(-4/3)), a=a0+eps s, p_a=p/eps, eps=T^(-1/3).
e=sp.Rational(-1,3); print("5. powers of T: d_s G:",e+1-sp.Rational(2,3),"; d_u G:",1-sp.Rational(4,3),"; d_a Z on Gamma_van enters with",e)
# 6. discriminant in P^2=Sym^2 P^1: lines x1=w_i, conic x1=x2: number of crossings and tangencies.
print("6. crossings",comb(6,2),", tangencies 6, Euler number of P^2 minus discriminant:",3-(6*2-15+2-6))
# 7. Euler characteristic of P^2 with values in j_*Lambda^2(Gamma), Gamma of rank 6; stalks = invariants of the local group:
#    open 15; one node: 1+6+4=11; crossing (two blocks): 3+(1+2+2)=8; deep line (block without invariants + rank 4 constant): 1+6=7.
chi=[10,6*(2-6)+(2-6),15,6]; rk=[15,11,8,7]; X=sum(p*q for p,q in zip(chi,rk))
print("7. chi(P^2,j_*Lambda^2) =",X,"; so IH^2 = 1+x with x =",X-3)
xx=X-3
print("   genus 2: even Betti numbers 1,1,1+x,(1+x)+rank =",(1,1,1+xx,1+xx),"+ rank at 0; known 1,1,2,2, so rank 0; b_3 = 4 from the conic (known 4)")
print("   6 points: b_2 = 1+6, b_4 = 1+x+6+15 =",1+xx+21,"(known 23), b_6 - (1+x+21) =",49-(1+xx+21))
