"""Independent generation: grow decorated trees outward from the e8 curve using only local matter/gauging rules and negative-definiteness.
No blow-ups and no vanishing orders. For a rooted subtree, x = n - sum 1/x_child > 0; a component on the e8 curve lowers it by 1/x_root <= 6.
Only at the end: the tree must blow down to nothing. Trees with up to SMAX curves per component."""
import sys,pickle,itertools
from fractions import Fraction as Q
from generate import *
import generate as G
SMAX=int(sys.argv[2])
from functools import lru_cache
CURVES=[(n,a) for n in range(1,9) for a in algs(n)]
@lru_cache(None)
def pairs(u,v,t):
    return node_ok(u[0],u[1],[(v[0],v[1],t)]) and (v[1]==('e',8) or node_ok(v[0],v[1],[(u[0],u[1],t)]))
def modes(u,v): return ['s','v'] if u[1] and v[1] and {u[1][0],v[1][0]}=={'sp','so'} and so(7) in(u[1],v[1]) else [None]
@lru_cache(None)
def options(u): return [(v,t) for v in CURVES for t in modes(u,v) if pairs(u,v,t) and not(u[0]==1 and v[0]==1)]
@lru_cache(None)
def grow(u,parent,t,b,size):
    """subtrees rooted at curve u=(n,alg) hanging from `parent`, with x>=b and at most `size` curves: list of (tree,x,curves)"""
    n=u[0]
    if n<b: return ()
    out=[]; pn=[(parent[0],parent[1],t)]
    def rec(start,ch,x,left,nb):
        out.append(((u,t,tuple(c[0] for c in ch)),x,size-left))
        if left==0 or x<=b: return
        cb=1/(x-b)                                      # each further child needs 1/x_c <= x-b
        for i in range(start,len(opt)):
            v,s=opt[i]
            if v[0]<cb or not node_ok(n,u[1],nb+[(v[0],v[1],s)]): continue
            for c in grow(v,u,s,cb,left):
                rec(i,ch+[c],x-1/c[1],left-c[2],nb+[(v[0],v[1],s)])
    opt=options(u); rec(0,[],Q(n),size-1,pn); return tuple(out)
def flat(tr):
    n=[0]; e=[]; al={0:('e',8)}; md={}
    def go(t,p):
        k=len(n); n.append(t[0][0]); al[k]=t[0][1]; e.append(frozenset((p,k))); md[e[-1]]=t[1]
        for c in t[2]: go(c,k)
    go(tr,0); return n,e,al,md
def drop(n,e):
    """blow down -1 curves; None unless everything contracts through normal crossings"""
    n={i:x for i,x in enumerate(n)}; E=set(e); k=0
    while len(n)>1:
        c=[i for i in n if i and n[i]==1]
        if not c: return None
        i=c[0]; nb=[next(iter(x-{i})) for x in E if i in x]
        if len(nb)>2: return None
        for j in nb:
            if j==0: k+=1
            else: n[j]-=1
        E={x for x in E if i not in x}
        if len(nb)==2: E.add(frozenset(nb))
        del n[i]
    return k
root=(1,None); e8=(12,('e',8)); comp={}; cnt=0; big=0
for tr,x,s in grow(root,e8,None,Q(1,6),SMAX):
    cnt+=1; k=1/x
    if k.denominator!=1: continue
    n,e,al,md=flat(tr)
    if drop(n,e)!=k or not dtype_ok(n,al,adjof(n,e)): continue
    if s==1: continue
    comp[key(n,frozenset(e),al,md)]=(int(k),n,e,al,md); big=max(big,s)
print('trees grown',cnt,'components that contract',len(comp),'largest',big,'curves; bound',SMAX,flush=True)
C=sorted(comp.values(),key=lambda c:c[0]); res={}
def combine(i,left,ch):
    n=[6-left]; e=[]; al={0:('e',8)}; md={}
    for _,m,d,a,mo in ch:
        o=len(n)-1; f=lambda j:j+o if j else 0
        n+=m[1:]; 
        for x in d: y=frozenset(map(f,x)); e.append(y); md[y]=mo[x]
        for j in a:
            if j: al[f(j)]=a[j]
    res[key(n,frozenset(e),al,md)]=1
    for j in range(i,len(C)):
        if C[j][0]<=left: combine(j,left-C[j][0],ch+[C[j]])
combine(0,6,[])
old={key(n,frozenset(e),al,md) for n,e,al,md in pickle.load(open(sys.argv[1],'rb'))}
print('diagrams, second method',len(res),' first method',len(old),' identical sets:',set(res)==old)
for k in set(res)-old: print('  only second',k)
for k in old-set(res): print('  only first',k)
