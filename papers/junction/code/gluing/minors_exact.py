# Context (true and complete): mathematics, calibrated geometry (Cayley four-folds in flat eight-space, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""EXACT (integer and rational arithmetic).  The graph equation (2.6) of proof4.md (the four minors) is a consequence of the Cayley condition.
If xi is a Cayley plane and A in so(8), then d/dt Phi(e^{tA} xi) = 0 at t = 0, because Phi is maximal there.  So the 4-forms A.Phi vanish on Cayley planes.
On a graph v(z,s), w(z,s) the pull-back of tau_1, tau_2 below is N_1, N_2 times dz^dzb^ds^dsb.  Test: tau_1, tau_2 are in the complex span of {A.Phi} (dimension 7)."""
import itertools
from fractions import Fraction as Fr
def sgn(p):
    s=1; p=list(p)
    for i in range(len(p)):
        for j in range(i+1,len(p)):
            if p[i]>p[j]: s=-s
    return s
class G:                                                     # Gaussian rationals
    def __init__(s,a,b=0): s.a,s.b=Fr(a),Fr(b)
    def __add__(s,o): return G(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return G(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return G(s.a*o.a-s.b*o.b,s.a*o.b+s.b*o.a)
    def inv(s): n=s.a**2+s.b**2; return G(s.a/n,-s.b/n)
    def z(s): return s.a==0 and s.b==0
O=G(0); I1=G(0,1)
def wedge(*f):                                               # f: 1-forms, lists of 8 G ; result dict sorted index -> G
    r={():G(1)}
    for g in f:
        q={}
        for k,c in r.items():
            for i in range(8):
                if g[i].z() or i in k: continue
                t=k+(i,); s=tuple(sorted(t)); q[s]=q.get(s,O)+c*g[i]*G(sgn(t))
        r=q
    return {k:c for k,c in r.items() if not c.z()}
def add(*t):
    r={}
    for c,f in t:
        for k,x in f.items(): r[k]=r.get(k,O)+G(c)*x
    return {k:x for k,x in r.items() if not x.z()}
e=[[G(1) if i==j else O for j in range(8)] for i in range(8)]
cf=lambda i,s:[e[2*i][j]+G(0,s)*e[2*i+1][j] for j in range(8)]
z,v,w,s=[cf(i,1) for i in range(4)]; zb,vb,wb,sb=[cf(i,-1) for i in range(4)]      # coordinates z,v,w,s ; x,y,...,h,sigma
P=wedge(z,v,w,s); re={k:G(c.a) for k,c in P.items() if c.a!=0}
Phi=add((1,re),*[(1,wedge(e[2*i],e[2*i+1],e[2*j],e[2*j+1])) for i,j in itertools.combinations(range(4),2)])
def act(i,j):                                                # derivation e^i -> e^j, e^j -> -e^i on Phi
    r={}
    for k,c in Phi.items():
        for a,b,t in ((i,j,1),(j,i,-1)):
            if a in k and b not in k: q=tuple(b if x==a else x for x in k); u=tuple(sorted(q)); r[u]=r.get(u,O)+c*G(t*sgn(q))
    return {k:x for k,x in r.items() if not x.z()}
t1=add((2,wedge(z,zb,s,v)),(2,wedge(wb,zb,s,sb)),(2,wedge(v,vb,wb,zb)),(2,wedge(s,v,w,wb)))
t2=add((2,wedge(z,zb,wb,sb)),(-2,wedge(z,v,s,sb)),(2,wedge(v,vb,wb,sb)),(-2,wedge(z,v,w,wb)))
idx=list(itertools.combinations(range(8),4))
def rank(vs):
    rows=[[f.get(k,O) for k in idx] for f in vs]; r=0
    for c in range(len(idx)):
        p=next((i for i in range(r,len(rows)) if not rows[i][c].z()),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]; q=rows[r][c].inv(); rows[r]=[x*q for x in rows[r]]
        for i in range(r+1,len(rows)):
            if not rows[i][c].z(): f=rows[i][c]; rows[i]=[x-f*y for x,y in zip(rows[i],rows[r])]
        r+=1
        if r==len(rows): break
    return r
B=[act(i,j) for i,j in itertools.combinations(range(8),2)]
conj=lambda f:{k:G(c.a,-c.b) for k,c in f.items()}
print('dimension of the span of A.Phi, A in so(8):',rank(B)); print('with tau_1, tau_2 and their conjugates added:',rank(B+[t1,t2,conj(t1),conj(t2)])); print('rank of tau_1, tau_2 and conjugates:',rank([t1,t2,conj(t1),conj(t2)]))
bad=add((1,t1),(1,wedge(v,vb,wb,zb))); print('control, one coefficient changed:',rank(B+[bad]))
