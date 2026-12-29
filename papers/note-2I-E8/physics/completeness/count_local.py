"""Second exact count of the E8-classes of homomorphisms SL(2,5)->E8(C). Subject: Lie groups (representation theory); nothing here concerns cryptography.
It shares with count.py only the moves between Levi subgroups; no list of representations, no table for E6, E7, E8.
Theorem (Jin-Wang, arXiv:2611.34633, Cor. 14.2): for a simply connected simple compact L with d2+d3+d5 = dim L, a homomorphism rho of 2I=<x,y,z|x^2=y^3=z^5=xyz>
with finite centraliser is determined by the classes of rho(x), rho(y), rho(z); these are exactly the triples (t2,t3,t5) with t_m^m = h, the same h in Z(L), h^2=1,
and centraliser of the smallest possible dimension d_m. If d2+d3+d5 > dim L there is none.
A class t with t^m central is a point a/m of the alcove: integers a_j>=0 on the simple roots, sum marks_j a_j <= m; t^m = exp(2 pi i sum a_j omega_j)."""
import itertools,sys
from fractions import Fraction as Q
from collections import Counter
import numpy as np
argv=sys.argv
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): import count as K     # only move(), comps, shape, highest and the Levi bookkeeping are used
from homs import highest
def posroots(B):
    """coefficients of the positive roots of the component B on its simple roots"""
    n=len(B); C=np.array([[K.ip(a,b) for b in B] for a in B]); R={tuple(int(i==j) for j in range(n)) for i in range(n)}; q=list(R)
    for r in q:
        for i in range(n):
            s=list(r); s[i]-=int(np.dot(C[i],r)); s=tuple(s)
            if min(s)>=0 and s not in R: R.add(s); q.append(s)
    return np.array(sorted(R)),C
memo={}
def elliptic(B):
    key=tuple(K.ip(a,b) for a in B for b in B)
    if key in memo: return memo[key]
    P,C=posroots(B); n=len(B); marks=P[P.sum(1).argmax()]; dim=n+2*len(P); inv=np.linalg.inv(C); D=0; cl={}
    det=round(np.linalg.det(C)); adj=np.rint(inv*det).astype(int)
    for m in(2,3,5):
        pts=[]
        def rec(i,left,a):
            if i==n: pts.append(tuple(a)); return
            for v in range(left//int(marks[i])+1): rec(i+1,left-v*int(marks[i]),a+[v])
        rec(0,m,[]); d={a:n+2*int(((P@np.array(a))%m==0).sum()) for a in pts}; dm=min(d.values()); D+=dm; cl[m]={}
        for a in pts:
            if d[a]==dm:
                h=tuple(int(x)%det for x in adj@np.array(a))          # class of sum a_j omega_j in P/Q
                if all(2*x%det==0 for x in h): cl[m].setdefault(h,[]).append(a)
    assert D>=dim
    memo[key]=(D-dim,[t for h in cl[2] for t in itertools.product(cl[2][h],cl[3].get(h,[]),cl[5].get(h,[]))] if D==dim else [])
    return memo[key]
if __name__=='__main__':
    seen={}; states=set()
    for J in K.jt:
        B=[K.I[i] for i in J]; cs=K.comps(B); opts=[]
        for c in cs:
            el=elliptic([B[i] for i in c]); seen[K.shape(B,c)[0]+str(len(c))]=(len(el[1]),el[0]); opts.append([(c,t) for t in el[1]])
        for ch in itertools.product(*opts):
            d={J[i]:(t[0][k],t[1][k],t[2][k]) for c,t in ch for k,i in enumerate(c)}
            states.add((J,tuple(d[j] for j in J)))
    print('homomorphisms with finite centraliser into each simply connected group (number, excess dimension):')
    print('  ',', '.join(f'{k}: {v[0]}'+(f' (excess {v[1]})' if v[1] else '') for k,v in sorted(seen.items())))
    par={s:s for s in states}
    def find(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for s in states:
        J,l=s
        for r in range(8):
            if r in J: continue
            img,J2=K.mv[J,r]; d={img[j]:v for j,v in zip(J,l)}; k=(J2,tuple(d[j] for j in J2)); assert k in par; par[find(s)]=find(k)
    orb=Counter(K.jt[find(s)[0]] for s in states if find(s)==s)
    print('states',len(states),' classes',sum(orb.values()))
    print('same number as count.py for every Levi type:',all(orb.get(t,0)==K.tot.get(t,0) for t in K.types),[(t,orb.get(t,0),K.tot.get(t,0)) for t in K.types if orb.get(t,0)!=K.tot.get(t,0)])
    print('TOTAL',sum(orb.values()))
