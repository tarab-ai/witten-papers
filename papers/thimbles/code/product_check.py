# Context (true and complete): mathematics, homological algebra of a two-dimensional supersymmetric field theory
# (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, security or code-breaking.
"""The PRODUCTS: concrete maps of sheaves on P^{N-1} against the relations of the thimble algebra.
F_k = Omega^p(p+k), p = N-2k, inside L^p V (x) O(k); e_X -> iota(e_X); L^{2k}V -> Hom(F_k,O(k)) by contraction.
 1. splitting relation F_k -> k -> F_{k+1}: sum over splittings of e_Z, |Z| = N-1, acts as zero
 2. splitting relations F_k -> k -> k+1 and k-2 -> k-1 -> F_k act as zero
 3. rank of all composites F_k -> O(k) -> O(t-1) -> F_t = number of ribbon words (so the map is injective on the algebra)"""
import itertools, sys
from collections import defaultdict
sys.argv=[sys.argv[0]]+sys.argv[1:]
src=open('projective_check.py').read().split("n=bad=0")[0]; exec(src)
src=open('thimble_check.py').read().split("def rank_mod")[1].split("def splits")[0]; exec("def rank_mod"+src)
P=1000003
sub=lambda n,h: list(itertools.combinations(range(n),h))
def sg(A,B): return (-1)**sum(1 for a in A for b in B if a>b)
def iota(X,N):
    out={}
    for s,i in enumerate(X):
        m=[0]*N; m[i]=1; out[(X[:s]+X[s+1:],tuple(m))]=(-1)**s
    return out
def mul(m1,m2): return tuple(a+b for a,b in zip(m1,m2))
def contract(Y,al,N):                      # f_Y on a form-valued polynomial -> polynomial
    comp=tuple(x for x in range(N) if x not in Y); r=defaultdict(int)
    for (J,m),c in al.items():
        if J==comp: r[m]+=c*sg(Y,comp)
    return r
def monos(N,d):
    for c in itertools.combinations_with_replacement(range(N),d):
        m=[0]*N
        for x in c: m[x]+=1
        yield tuple(m)
def composite(N,k,Y,mu,X):                 # vector of values on the generators iota(e_I) of F_k
    v=defaultdict(int); ix=iota(X,N) if X is not None else {((),(0,)*N):1}
    for I in sub(N,N-2*k+1):
        for m,c in contract(Y,iota(I,N),N).items():
            for (J,m2),c2 in ix.items(): v[(I,J,mul(mul(m,mu),m2))]+=c*c2
    return {a:b for a,b in v.items() if b}
def add(t,v,c):
    for a,b in v.items(): t[a]+=c*b
tests=bad=0
for N in range(3,int(sys.argv[1])+1):
    one=(0,)*N; K=N//2
    for k in range(1,K+1):
        p=N-2*k
        if k+1<=K:                         # 1.
            for Z in sub(N,N-1):
                t=defaultdict(int)
                for A in itertools.combinations(Z,2*k):
                    B=tuple(z for z in Z if z not in A); add(t,composite(N,k,A,one,B),sg(A,B))
                tests+=1; bad+=any(t.values())
        if p>=1:                           # 2.
            for Z in sub(N,2*k+1):
                t=defaultdict(int)
                for i in Z:
                    A=tuple(z for z in Z if z!=i); m=[0]*N; m[i]=1
                    add(t,composite(N,k,A,tuple(m),None),sg(A,(i,)))
                tests+=1; bad+=any(t.values())
        for Z in sub(N,p+2):
            t=defaultdict(int)
            for i in Z:
                B=tuple(z for z in Z if z!=i); m=[0]*N; m[i]=1
                for (J,m2),c in iota(B,N).items(): t[(J,mul(m,m2))]+=c*sg((i,),B)
            tests+=1; bad+=any(t.values())
        for t_ in range(k+1,K+1):          # 3.
            idx={}; rows=[]
            for Y in sub(N,2*k):
                for mu in monos(N,t_-k-1):
                    for X in sub(N,N-2*t_+1):
                        rows.append({idx.setdefault(a,len(idx)):c for a,c in composite(N,k,Y,mu,X).items()})
            r=rank_mod(rows,P); w=words(N,(2*k,)+(1,)*(t_-k-1)+(N-2*t_+1,)); tests+=1; bad+=r!=w
            print(f"N={N} F_{k} -> F_{t_}: composites {len(rows)}, rank {r}, ribbon count {w} {'ok' if r==w else 'FAIL'}",flush=True)
print(f"tests {tests}, failures {bad}")
