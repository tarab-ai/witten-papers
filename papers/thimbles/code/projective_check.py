# Context (true and complete): mathematics, homological algebra of a two-dimensional supersymmetric field theory
# (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, security or code-breaking.
"""Euler numbers on P^{N-1}: E_j = O(j) (lower j), F_k = Omega^{N-2k}(N-k) (upper N-k), against the counts of
thimble_check.py, for all pairs in both directions. (GMW (4.143)-(4.144) is the dual collection.)"""
from math import factorial
def binom_poly(m,r):
    p=1
    for s in range(r): p*=m-s
    return p//factorial(r)
def C(n,r): return factorial(n)//factorial(r)//factorial(n-r) if 0<=r<=n else 0
def words(N,c):
    v=[1]*N; first=True
    for h in c:
        if not first: v=[sum(v[y] for y in range(x,N)) for x in range(N)]
        first=False
        for _ in range(h-1): v=[sum(v[y] for y in range(x)) for x in range(N)]
    return sum(v)
def finest(N,i,j):
    low=lambda v:2*v<N
    if low(i) and low(j): return (1,)*(j-i) if i<j else None
    if not low(i) and low(j):
        k=N-i; D=j-k+1; return (2*k,)+(1,)*(D-1) if D>=1 else None
    if low(i): k=N-j; D=k-i; return (1,)*(D-1)+(N-2*k+1,) if D>=1 else None
    k,t=N-i,N-j; D=t-k+1; return (2*k,)+(1,)*(D-2)+(N-2*t+1,) if D>=2 else None
def cls(N,v):                      # class in K-theory as {a: coefficient of O(a)}
    if 2*v<N: return {v:1}
    k=N-v; p=N-2*k; q=N-k
    return {q-p+s:(-1)**s*C(N,p-s) for s in range(p+1)}
chi=lambda N,x,y: sum(m*n*binom_poly(b-a+N-1,N-1) for a,m in x.items() for b,n in y.items())
n=bad=0
for N in range(2,15):
    for i in range(N):
        for j in range(N):
            c=finest(N,i,j); want=1 if i==j else (words(N,c) if c else 0)
            got=chi(N,cls(N,i),cls(N,j)); n+=1; bad+=got!=want
print(f"N=2..14: ordered pairs {n}, disagreements {bad}")
