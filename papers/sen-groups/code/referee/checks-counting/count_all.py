# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of magnetic
# monopoles on R^3 (generalised Sen conjecture). It has nothing to do with cryptography, code-breaking or security.
# REFEREE CHECK of the recursion (1.7), Theorem 1.1 and Corollary 1.2, with own code for the root systems (from Cartan matrices).
# chi(m,lam) is NOT taken from Lemma 6.7 but from point counts: the generating function of based maps P^1 -> G/B over F_Q,
#   sum_m #M_m(F_Q) z^m = prod_{coroots c>0} (1-Q^{|c|} z^c)/(1-Q^{|c|+1} z^c)     (Gindikin-Karpelevich),
# and for a character of order n of the invertible function F the same with c replaced by n_c c, n_c = n/gcd(n,nu_c)
# (metaplectic version; for B2 it was compared with an enumeration in b2_maps.py).  Its value /(Q-1) at Q=1 is chi.
# Then the recursion sum_{n|m} h(m/n,lam) = chi(m,lam) is solved, and sum over lam in (1/N)Z mod (1/nu_m)Z is compared
# with phi(k) nu_a/nu_m.  Also: smallest charges where the strongly centred space carries more than phi(k) forms.
from fractions import Fraction as Fr
from math import gcd
from functools import reduce, lru_cache
import itertools
def cartan(t,n):
    A=[[2 if i==j else 0 for j in range(n)] for i in range(n)]        # A[i][j]=alpha_j(alpha_i^v)
    def e(i,j,a=-1,b=-1): A[i][j]=a; A[j][i]=b
    if t in 'ABCF':
        for i in range(n-1): e(i,i+1)
    if t=='B': A[n-1][n-2]=-2                                        # last root short: a_{n-1}(a_n^v)=-2
    if t=='C': A[n-2][n-1]=-2                                        # last root long
    if t=='F': A[2][1]=-2                                            # roots 3,4 short
    if t=='G': e(0,1); A[1][0]=-3                                    # root 2 short
    if t=='D':
        for i in range(n-2): e(i,i+1)
        e(n-3,n-1)
    if t=='E':
        for i,j in ((0,2),(2,3),(3,4),(4,5),(1,3))+(((5,6),) if n>6 else ()): e(i,j)
    return A
def system(t,n):
    A=cartan(t,n); nu=[1]*n
    if t=='B': nu[n-1]=2
    if t=='C': nu=[2]*(n-1)+[1]
    if t=='F': nu=[1,1,2,2]
    if t=='G': nu=[1,3]
    # symmetric form (a_i^v,a_j^v)=nu_i alpha_i(a_j^v)
    S=[[nu[i]*A[j][i] for j in range(n)] for i in range(n)]
    assert all(S[i][j]==S[j][i] for i in range(n) for j in range(n)), (t,n,S)
    # coroots by reflections s_i: c -> c - alpha_i(c) a_i^v
    pos={tuple(int(i==j) for j in range(n)) for i in range(n)}; new=set(pos)
    while new:
        nx=set()
        for c in new:
            for i in range(n):
                a=sum(c[j]*A[j][i] for j in range(n)); d=list(c); d[i]-=a; d=tuple(d)
                if min(d)>=0 and d not in pos: nx.add(d)
        pos|=nx; new=nx
    nuc={c:sum(S[i][j]*c[i]*c[j] for i in range(n) for j in range(n))//2 for c in pos}
    return nu,nuc
def test(t,n,H):
    nu,nuc=system(t,n); cor=sorted(nuc)
    r=len(nu); bad=0; cnt=0; more=[]
    charges=[m for m in itertools.product(range(H+1),repeat=r) if 0<sum(m)<=H]
    def chi(m,lam):
        q=lam.denominator; x=0
        for c in cor:
            nc=q//gcd(q,nuc[c]); d=[nc*y for y in c]
            k=next(m[i]//d[i] for i in range(r) if d[i])
            if k>=1 and all(m[i]==k*d[i] for i in range(r)): x+=1
        return x
    @lru_cache(None)
    def h(m,lam):
        g=reduce(gcd,m); return chi(m,lam)-sum(h(tuple(x//k for x in m),lam) for k in range(2,g+1) if g%k==0)
    for m in charges:
        N=reduce(gcd,[m[i]*nu[i] for i in range(r)]); num=1 if any(m[i] and nu[i]==1 for i in range(r)) else max(nu)
        L=[Fr(j,N) for j in range(N//num)]; hs=[h(m,l) for l in L]; tot=sum(hs); cnt+=len(L)
        g=reduce(gcd,m); p=tuple(x//g for x in m)
        if p in nuc:
            k=g; phi=sum(1 for x in range(1,k+1) if gcd(x,k)==1); want=phi*nuc[p]//num
            wl=[1 if gcd(k,int(l*k*nuc[p]))==1 else 0 for l in L]      # l = lam*k*nu_a ; gcd(k,0)=k
            if k==1 and tot>1: more.append((p,tot))
            # Euler number of the strongly centred space = number of components x k
            if sum(chi(m,l) for l in L)!=k*nuc[p]//num: bad+=1
        else: want=0; wl=[0]*len(L)
        if tot!=want or hs!=wl or min(hs)<0: bad+=1; print("   MISMATCH",t,n,m,hs,want)
    print(f"{t}{n}: {len(cor)} positive coroots, {len(charges)} charges of height <= {H}, {cnt} pairs (m,lam): mismatches {bad}; coroots with more than one form on the strongly centred space: {more[:6]}{' ...' if len(more)>6 else ''}")
for a in (('A',1,14),('A',2,12),('A',3,9),('A',4,7),('B',2,12),('B',3,9),('B',4,7),('C',3,9),('C',4,7),('D',4,8),('D',5,6),('E',6,6),('E',7,5),('F',4,9),('G',2,14)): test(*a)
