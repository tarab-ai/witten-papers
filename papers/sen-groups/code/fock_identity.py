# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of
# magnetic monopoles on R^3 (generalised Sen conjecture). Nothing here concerns cryptography, code-breaking or security.
# For every simple type of small rank, every magnetic charge m (coefficients in simple coroots) up to a height, and every
# lambda with lambda m* in the root lattice:
#   chi(m,lam)  = twisted Euler characteristic = 1 if m is a multiple of a positive coroot, else 0   (fixed points of the torus)
#   chi2(m,lam) = the same number from the product formula over roots with n_alpha = q/gcd(q,nu_alpha)
#   B(m,lam)    = defined by  sum_{n>=1} B(m/n,lam) = chi(m,lam)     (what the method gives)
#   S(m,lam)    = S-duality: 1 iff m = k alpha^vee, lam m* = l alpha, gcd(k,l)=1
# Checks: B = S, chi = chi2, lam (m,m) is an even integer.  Exact arithmetic.
from fractions import Fraction as F
from math import gcd
import itertools, sys
def cartan(t,r):
    A=[[2 if i==j else 0 for j in range(r)] for i in range(r)]
    def e(i,j,a=-1,b=-1): A[i][j]=a; A[j][i]=b
    if t in "ABCFG":
        for i in range(r-1): e(i,i+1)
    # A[i][j] = <alpha_i, alpha_j^vee>
    if t=="B": e(r-2,r-1,-2,-1)      # last root short:  <a_{r-1}(long), a_r^vee> = -2
    if t=="C": e(r-2,r-1,-1,-2)      # last root long
    if t=="F": e(1,2,-2,-1)
    if t=="G": e(0,1,-3,-1)          # alpha_1 long, alpha_2 short
    if t=="D":
        for i in range(r-2): e(i,i+1)
        e(r-3,r-1)
    if t=="E":
        for i in range(r-2): e(i,i+1)
        e(2,r-1)
    return A
def data(t,r):
    A=cartan(t,r)
    # nu_i = (alpha_i^vee,alpha_i^vee)/2, with (alpha_i^vee,alpha_j^vee) = nu_i A[i][j]
    nu=[None]*r; nu[0]=F(1); todo=[0]
    while todo:
        i=todo.pop()
        for j in range(r):
            if A[i][j] and nu[j] is None: nu[j]=nu[i]*F(A[i][j],A[j][i]); todo.append(j)
    m=min(nu); nu=[int(x/m) for x in nu]
    # positive roots in simple roots
    roots={tuple(int(i==j) for j in range(r)) for i in range(r)}; new=set(roots)
    while new:
        nxt=set()
        for b in new:
            for j in range(r):
                c=sum(b[i]*A[i][j] for i in range(r))      # <b,alpha_j^vee>
                x=list(b); x[j]-=c; x=tuple(x)
                if all(v>=0 for v in x) and x not in roots: nxt.add(x)
        roots|=nxt; new=nxt
    out=[]
    for b in roots:
        # alpha^vee = nu_alpha alpha* ; (alpha,alpha) = sum b_i b_j A_ij * |alpha_j|^2/2, |alpha_j|^2 = 2/nu_j
        n2=sum(F(b[i]*b[j]*A[i][j],nu[j]) for i in range(r) for j in range(r))   # = (alpha,alpha)
        na=2/n2; cv=tuple(na*b[i]/nu[i] for i in range(r))
        assert na.denominator==1 and all(c.denominator==1 for c in cv)
        out.append((b,int(na),tuple(int(c) for c in cv)))
    return A,nu,out
def run(t,r,H,verbose=()):
    A,nu,roots=data(t,r); nchecks=0; Bc={}
    def mult(m,v):
        k={F(a,b) for a,b in zip(m,v) if b}; 
        if len(k)==1 and all(b or not a for a,b in zip(m,v)):
            k=k.pop()
            if k.denominator==1 and k>0: return int(k)
        return 0
    ms=[m for m in itertools.product(range(H+1),repeat=r) if 0<sum(m)<=H]; ms.sort(key=sum)
    def B(m,lam):
        key=(m,lam)
        if key in Bc: return Bc[key]
        if any((lam*mi*n).denominator!=1 for mi,n in zip(m,nu)): return 0
        chi=int(any(mult(m,v) for _,_,v in roots))
        q=lam.denominator
        chi2=sum(1 for b,na,v in roots if mult(m,v) and mult(m,v)%(q//gcd(q,na))==0)
        assert chi==chi2,(t,r,m,lam)
        g=0
        for x in m: g=gcd(g,x)
        val=chi-sum(B(tuple(x//n for x in m),lam) for n in range(2,g+1) if g%n==0)
        Bc[key]=val; return val
    for m in ms:
        N=0
        for mi,n in zip(m,nu): N=gcd(N,mi*n)
        tot=[]
        for l in range(N):
            lam=F(l,N); b=B(m,lam); S=0
            for rt,na,v in roots:
                k=mult(m,v)
                if k:
                    ll=lam*k*na; assert ll.denominator==1
                    if gcd(k,int(ll))==1: S+=1
            quad=lam*sum(m[i]*m[j]*nu[i]*A[i][j] for i in range(r) for j in range(r))
            assert quad.denominator==1 and quad%2==0
            assert b==S,(t,r,m,lam,b,S); nchecks+=1; tot.append(b)
        if m in verbose: print(f"   {t}{r} m={m}: N={N}, number of L2 forms for lambda=l/N, l=0..N-1: {tot}")
    print(f"{t}{r}: {len(roots)} positive roots, {len(ms)} charges of height <= {H}, {nchecks} pairs (m,lambda): identity, S-duality, evenness all hold"); sys.stdout.flush()
if __name__=="__main__":
    run("A",1,12,verbose=[(k,) for k in (1,2,3,4,6)])
    run("A",2,12,verbose=[(1,1),(2,0),(2,1),(2,2),(3,3),(4,4),(3,1)])
    run("A",3,10,verbose=[(1,1,1),(1,2,1),(2,2,2),(1,0,1),(2,2,0)])
    run("A",4,8); run("A",5,7)
    run("B",2,12,verbose=[(1,1),(2,1),(1,2),(2,2),(4,2)])
    run("B",3,9); run("C",3,9); run("B",4,8); run("C",4,8)
    run("D",4,9,verbose=[(1,2,1,1),(1,1,1,1),(1,2,1,0)])
    run("D",5,8); run("E",6,7); run("F",4,10); run("G",2,14,verbose=[(1,1),(1,2),(2,1),(3,1),(3,2)])
