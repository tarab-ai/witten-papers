"""Subject: Lie groups (root system of E8); nothing here concerns cryptography.
Claim used in the proof of Theorem 2 (../../note.tex): every subsystem of E8 of type A2+3A1, A4+2A1, 2A2+2A1 is the root system of a Levi subgroup.
Since E8 has one class of Levi subgroups of each of these types, each type is then a single class.
Test: a subsystem S is of Levi type exactly when the roots in its rational span are S itself. W(E8) is transitive on bases of A2 and of A4
(minuscule orbits 240, 56, 27, 16 for E8, E7, E6, D5), so one A2 or A4 is fixed and all completions are listed.
Control: types with two classes in Dynkin's list (4A1, A3+2A1) must show both kinds."""
import itertools
from fractions import Fraction
R=[]
for i,j in itertools.combinations(range(8),2):
    for a in(2,-2):
        for b in(2,-2):
            v=[0]*8; v[i]=a; v[j]=b; R.append(tuple(v))
for s in itertools.product((1,-1),repeat=8):
    if s.count(-1)%2==0: R.append(s)
assert len(R)==240
ip=lambda x,y:sum(a*b for a,b in zip(x,y))//4
def inspan(B):
    """number of roots in the rational span of B (exact elimination)"""
    M=[]; 
    for b in B:
        v=[Fraction(x) for x in b]
        for p,m in M: v=[x-v[p]*y for x,y in zip(v,m)] if v[p] else v
        p=next(i for i,x in enumerate(v) if x); v=[x/v[p] for x in v]
        M=[(q,[x-m[p]*y for x,y in zip(m,v)]) for q,m in M]+[(p,v)]
    n=0
    for r in R:
        v=list(r)
        for p,m in M:
            c=r[p]
            if c: v=[x-c*y for x,y in zip(v,m)]
        n+=not any(v)
    return n
def chain(n):
    c=[R[0]]
    while len(c)<n: c.append(next(r for r in R if ip(r,c[-1])==-1 and all(ip(r,x)==0 for x in c[:-1])))
    return c
half=lambda X:[r for r in X if r>tuple(-x for x in r)]
perp=lambda X,B:[r for r in X if all(ip(r,b)==0 for b in B)]
def ortho(X,k):
    """all sets of k mutually orthogonal roots, up to sign"""
    X=half(X)
    def go(i,c):
        if len(c)==k: yield tuple(c); return
        for j in range(i,len(X)):
            if all(ip(X[j],y)==0 for y in c): yield from go(j+1,c+[X[j]])
    return go(0,[])
def report(name,size,sets):
    from collections import Counter
    c=Counter(inspan(b) for b in sets); print(f'{name:9s} roots in the subsystem {size:2d};  roots in its span: number of completions {dict(c)}',' every one is of Levi type' if set(c)=={size} else ' more than one kind'); return set(c)=={size}
A2,A3,A4=chain(2),chain(3),chain(4)
a=report('A2+3A1',12,[A2+list(t) for t in ortho(perp(R,A2),3)])
b=report('A4+2A1',24,[A4+list(t) for t in ortho(perp(R,A4),2)])
E6=perp(R,A2); second=[(x,y) for x in half(E6) for y in E6 if ip(x,y)==-1]
c=report('2A2+2A1',16,[A2+list(p)+list(t) for p in second[:] for t in ortho(perp(E6,p),2)])
d=report('4A1',8,[[R[0]]+list(t) for t in ortho(perp(R,[R[0]]),3)]); e=report('A3+2A1',16,[A3+list(t) for t in ortho(perp(R,A3),2)])
print('claim holds for the three types:',a and b and c,';  control finds two kinds for 4A1 and A3+2A1:',not d and not e)
