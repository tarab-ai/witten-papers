# Context (true and complete): mathematics, homological algebra of a two-dimensional supersymmetric field theory
# (Gaiotto-Moore-Witten, arXiv:1506.04087, Sections 4.6 and 5.7). Nothing here concerns cryptography, security or code-breaking.
"""Cohomology of Hop(T_i,T_j) in the SU(N) theories of GMW, computed from their complexes (5.83)-(5.86) and their
differential (5.87)-(5.89), for ALL pairs of vacua, over Q, F_2, F_3.  Compared with
 (A) GMW's conjecture (5.92)-(5.94): dimensions of Sym and of hooks;
 (B) my claim for all four cases: cohomology only in the top degree, rank = number of words in {1..N}
     whose set of non-ascents (w_i >= w_{i+1}) is exactly the set of bars of the finest composition."""
import itertools, sys
from math import comb
from collections import defaultdict

def finest(N,i,j):
    """Column heights of the finest term, or None when Hop = 0. Vacuum v is lower if 2v<N, else upper, v=N-k."""
    low=lambda v:2*v<N
    if low(i) and low(j): return (1,)*(j-i) if i<j else None
    if not low(i) and low(j):
        k=N-i; D=j-k+1
        return (2*k,)+(1,)*(D-1) if D>=1 else None
    if low(i) and not low(j):
        k=N-j; D=k-i
        return (1,)*(D-1)+(N-2*k+1,) if D>=1 else None
    k,t=N-i,N-j; D=t-k+1
    return (2*k,)+(1,)*(D-2)+(N-2*t+1,) if D>=2 else None

def coarsenings(c):
    m=len(c)
    for mask in itertools.product((0,1),repeat=m-1):
        out=[c[0]]
        for b,x in zip(mask,c[1:]):
            if b: out.append(x)
            else: out[-1]+=x
        yield tuple(out)

def rank_mod(rows,p):
    """rank of a sparse integer matrix over F_p"""
    piv={}
    r=0
    for row in rows:
        row={c:v%p for c,v in row.items() if v%p}
        while row:
            c=min(row)
            if c not in piv:
                inv=pow(row[c],-1,p); piv[c]={k:v*inv%p for k,v in row.items()}; r+=1; break
            q=piv[c]; f=row[c]
            for k,v in q.items():
                nv=(row.get(k,0)-f*v)%p
                if nv: row[k]=nv
                else: row.pop(k,None)
    return r

def splits(S):
    """comultiplication e_S -> sum sign e_S1 (x) e_S2, both parts non-empty"""
    n=len(S)
    for r in range(1,n):
        for I in itertools.combinations(range(n),r):
            J=[x for x in range(n) if x not in I]
            inv=sum(1 for a in I for b in J if a>b)
            yield tuple(S[x] for x in I),tuple(S[x] for x in J),(-1)**inv

def cohomology(N,c,primes):
    terms=set(coarsenings(c)); m=len(c)
    byw=defaultdict(lambda:defaultdict(list))   # weight -> degree -> basis
    for t in terms:
        for el in itertools.product(*[list(itertools.combinations(range(N),h)) for h in t]):
            byw[tuple(sorted(sum(el,())))][len(t)-1].append(el)
    H={p:[0]*m for p in primes}
    for w,degs in byw.items():
        idx={d:{e:n for n,e in enumerate(b)} for d,b in degs.items()}
        rows={}
        for d,b in degs.items():
            R=[]
            for el in b:
                row=defaultdict(int)
                for s,S in enumerate(el):
                    for A,B,sg in splits(S):
                        new=el[:s]+(A,B)+el[s+1:]
                        if tuple(map(len,new)) in terms: row[idx[d+1][new]]+=sg*(-1)**s
                R.append(row)
            rows[d]=R
        for d in rows:                           # d^2 = 0
            if d+1 in rows:
                for row in rows[d]:
                    tot=defaultdict(int)
                    for k,v in row.items():
                        for k2,v2 in rows[d+1][k].items(): tot[k2]+=v*v2
                    assert not any(tot.values()),"d^2 != 0"
        for p in primes:
            rk={d:rank_mod(rows[d],p) for d in rows}
            for d in degs: H[p][d]+=len(degs[d])-rk.get(d,0)-rk.get(d-1,0)
    return H

def words(N,c):
    """number of words with non-ascents exactly at the bars of c (transfer count)"""
    v=[1]*N; first=True
    for h in c:
        if not first: v=[sum(v[y] for y in range(x,N)) for x in range(N)]
        first=False
        for _ in range(h-1): v=[sum(v[y] for y in range(x)) for x in range(N)]
    return sum(v)

hook=lambda N,l,m: sum((-1)**s*comb(N,l+s)*comb(N+m-2-s,N-1) for s in range(m))   # column l, row m
primes=(1000003,2,3); bad=0; n=0; miss=0
for N in range(2,int(sys.argv[1])+1):
    for i in range(N):
        for j in range(N):
            if i==j: continue
            c=finest(N,i,j)
            if c is None: continue
            H=cohomology(N,c,primes); top=len(c)-1
            w=words(N,c); low=lambda v:2*v<N
            if low(i) and low(j): g=comb(N+j-i-1,j-i); case='a'
            elif low(j): g=hook(N,2*(N-i),j-(N-i)+1); case='b'
            elif low(i): k=N-j; g=hook(N,N-2*k+1,k-i); case='c'
            else: g=None; case='d'
            ok=all(H[p][top]==w and not any(H[p][:top]) for p in primes) and g in (None,w)
            n+=1; bad+=not ok; miss+=case=='d'
            if N>=5 and len(c)>1: print(f"N={N} ({i},{j}) case {case} columns {c}: H={H[primes[0]]} words={w} GMW={g} {'ok' if ok else 'FAIL'}",flush=True)
print(f"pairs tested {n}, of them case d (not in GMW's conjecture) {miss}, failures {bad}")
