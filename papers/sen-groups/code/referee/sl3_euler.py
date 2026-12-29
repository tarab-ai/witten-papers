# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of
# magnetic monopoles on R^3 (generalised Sen conjecture). Nothing here concerns cryptography, code-breaking or security.
# REFEREE TEST (d): chi_c(M_m)_lambda for SU(3) by a route that uses neither fixed points of the torus nor the Gindikin-Karpelevich formula.
# Part 1.  Based rational maps P^1 -> Fl_3 of degree (a,b) are counted over F_Q for symbolic Q through splitting types of the rank 2
# subbundle E_2 of O^3 (E_2 = O(-i)+O(-j)) and the count of saturated line subbundles in it; homogeneity divides by |Fl_3(F_Q)|.
# Dividing by Q(Q-1) (translations of C, and C^*) and Q -> 1 gives chi_c of M_m^c for lambda = 0.
# The group Z_N of deck transformations acts freely on Mt^0, so chi_c(..)_lambda does not depend on lambda (N = gcd(a,b)): this gives lambda=1/2 for (2,2).
# Part 2.  Direct enumeration for (2,2) with the quadratic character of the invertible function
# D = Res(v1,v2) Res(w3,w2)/Res(v1,w3) (own derivation and own code), Q = 3, 5: the value for lambda = 1/2 itself.
# Part 3.  Strong Morse inequalities: P_small(x) - P_{H_c}(x) = (1+x) R(x), R >= 0, where P_small is the polynomial of Prop. 6.3.
import sympy as S, numpy as np, itertools
Q=S.symbols('Q')
E=lambda k:(Q**(k+1)-1)/(Q-1)              # effective divisors of degree k on P^1
def coprime(degs,memo={}):
    """number of tuples of binary forms of the given degrees (form = 0 if degree < 0) without common zero"""
    degs=tuple(sorted((max(d,-1) for d in degs),reverse=True))
    if degs in memo: return memo[degs]
    if degs[0]<0: return S.Integer(0)
    tot=Q**sum(d+1 for d in degs)-1
    for k in range(1,degs[0]+1): tot-=E(k)*coprime(tuple(d-k for d in degs))
    memo[degs]=S.factor(tot); return memo[degs]
def GL(n): return S.prod([Q**n-Q**i for i in range(n)])
def count(a,b):
    # triples (w1,w2,w3) of forms of degree b without common zero, up to scalars; E_2 = kernel, by splitting type
    allw=coprime((b,b,b))
    if b==0: types=[((0,0),allw)]
    elif b==1: types=[((0,1),allw)]
    elif b==2:
        ind=GL(3); types=[((1,1),ind),((0,2),allw-ind)]     # O(-1)^2 iff the three quadrics are independent
    tot=0
    for (i,j),n in types: tot+=n/(Q-1)*coprime((a-i,a-j))/(Q-1)
    return S.factor(tot/((Q**2+Q+1)*(Q+1)))
print("Part 1: number of based maps / (Q(Q-1)), and its value at Q=1")
for m in ((1,0),(1,1),(2,0),(2,1),(1,2),(3,1),(2,2),(3,2),(4,1),(4,2)):
    c=count(*m); r=S.factor(c/(Q*(Q-1))); print(f"  m={m}: {S.expand(r)}   chi_c = {r.subs(Q,1)}   [values Q=2,3: {c.subs(Q,2)}, {c.subs(Q,3)}]")
def enum(a,b,p,chi):
    pol=lambda n:np.array(list(itertools.product(range(p),repeat=n))).reshape(-1,n)      # low degree first
    A=pol(3*a); B=pol(3*b)
    v=[np.hstack([A[:,:a],np.ones((len(A),1),int)]),A[:,a:2*a],A[:,2*a:]]; w=[B[:,:b],B[:,b:2*b],np.hstack([B[:,2*b:],np.ones((len(B),1),int)])]
    def red(pz,q):  # q mod monic pz of degree n<=2, returns coefficients of degree < n
        n=pz.shape[1]-1; q=q.copy()%p
        for k in range(q.shape[1]-1,n-1,-1):
            q[:,k-n:k]=(q[:,k-n:k]-q[:,[k]]*pz[:,:n])%p; q[:,k]=0
        out=np.zeros((len(q),n),int); m=min(n,q.shape[1]); out[:,:m]=q[:,:m]; return out
    def res(pz,q):  # product of q over the roots of the monic polynomial pz
        r=red(pz,q); n=pz.shape[1]-1
        if n==1: return r[:,0]%p
        f,e=r[:,0],r[:,1]; c0,b0=pz[:,0],pz[:,1]; return (f*f-b0*e*f+c0*e*e)%p
    # incidence v.w=0 : linear in w for fixed v
    pairs=[]
    for i in range(len(A)):
        s=np.zeros((len(B),a+b+1),int)
        for k in range(3):
            for x in range(v[k].shape[1]): s[:,x:x+w[k].shape[1]]+=v[k][i,x]*w[k]
        j=np.where((s%p==0).all(1))[0]; pairs.append(np.stack([np.full(len(j),i),j],1))
    P=np.concatenate(pairs); V=[x[P[:,0]] for x in v]; W=[x[P[:,1]] for x in w]
    # no common zero over the algebraic closure: v1 and v2+t v3 coprime for some t in a large set <=> gcd trivial. n<=2: test by gcd degree
    def nocommon(q1,q2,q3):
        # root x of q1 with q2(x)=q3(x)=0 (roots in F_p or F_p^2): resultant of q1 with q2+T q3 vanishes identically in T
        n=q1.shape[1]-1; r2,r3=red(q1,q2),red(q1,q3)
        if n==1: return (r2[:,0]!=0)|(r3[:,0]!=0)
        c0,b0=q1[:,0],q1[:,1]; f=lambda u:(u[:,0]**2-b0*u[:,1]*u[:,0]+c0*u[:,1]**2)%p
        A0=f(r2);A2=f(r3);A1=(f((r2+r3)%p)-A0-A2)%p; return (A0!=0)|(A1!=0)|(A2!=0)
    def nocommon2(q1,q2,q3):
        ok=nocommon(q1,q2,q3); n=q1.shape[1]-1
        if n==2:      # two different roots x,y with q2(x)=0,q3(y)=0 may also kill the resultant only if q2(x)=q3(x)=0 or q2(y)=q3(y)=0: identity in T
            pass
        return ok
    ok=nocommon2(V[0],V[1],V[2])&nocommon2(W[2],W[1],W[0]); V=[x[ok] for x in V]; W=[x[ok] for x in W]; n=len(V[0])
    D=np.zeros(n,int); todo=np.ones(n,bool); inv=np.array([pow(x,p-2,p) for x in range(p)])
    for x,y,z in itertools.product(range(p),repeat=3):          # unipotent n fixes the base flag; D is invariant under it
        if not todo.any(): break
        i=np.where(todo)[0]; v1,v2,v3=[u[i] for u in V]; w1,w2,w3=[u[i] for u in W]
        nv1=v1.copy(); nv1[:,:a]+=x*v2+y*v3; nv2=v2+z*v3; nw2=w2-x*w1; nw3=w3.copy(); nw3[:,:b]+=(x*z-y)*w1-z*w2
        nv1%=p;nv2%=p;nw2%=p;nw3%=p; R=res(nv1,nw3); g=R!=0
        D[i[g]]=(res(nv1,nv2)*res(nw3,nw2)*inv[R]%p)[g]; todo[i[g]]=False
    return n,int(todo.sum()),D
print("Part 2: enumeration; sum of the quadratic character of D")
for (a,b),p in (((1,1),3),((1,1),5),((2,1),3),((2,1),5),((2,2),3),((2,2),5)):
    n,bad,D=enum(a,b,p,2); sq={x*x%p for x in range(1,p)}
    s=sum(1 if x in sq else -1 for x in D if x); z=int((D==0).sum())
    print(f"  m=({a},{b}) Q={p}: maps {n} (formula {count(a,b).subs(Q,p)}), no generic position {bad}, D=0 {z-bad}, character sum {s}, sum/(Q(Q-1)) = {S.Rational(s,p*(p-1))}  [Q^4 = {p**4}]")
x=S.symbols('x')
def small(species,extra=0): return 0
def fock(mult,degs):
    # mult = multiplicities of the different bound states, degs = their degrees
    N=sum(mult); p=x**(3*(N-1))*x**sum(k*d for k,d in zip(mult,degs))
    for k in mult: p*=x**(k-1)*(1+x)
    return S.expand(S.cancel(p/(1+x)))
print("Part 3: polynomials of small eigenvalues and Morse inequalities")
cases={
 "SU(3)(1,1), l=0":([fock([1],[2]),fock([1,1],[0,0])],x**4),
 "SU(3)(2,1), l=0":([fock([2,1],[0,0]),fock([1,1],[2,0])],x**5+x**8),
 "SU(3)(2,2), l=0":([fock([2,2],[0,0]),fock([1,1,1],[2,0,0]),fock([2],[2])],None),
 "SU(3)(2,2), l=1/2":([fock([1],[6]),fock([1,1],[2,2])],x**8),
 "SU(4)(1,1,1), l=0":([fock([1],[4]),fock([1,1],[2,0])*2,fock([1,1,1],[0,0,0])],x**8),
}
for k,(l,h) in cases.items():
    p=S.expand(sum(l)); line=f"  {k}: P_small = {p}, chi = {p.subs(x,-1)}"
    if h is not None:
        q,r=S.div(S.Poly(p-h,x),S.Poly(1+x,x)); line+=f"; H_c = {h}: (P_small-P_Hc)/(1+x) = {q.as_expr()}, rest {r.as_expr()}"
    print(line)
