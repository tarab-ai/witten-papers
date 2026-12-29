"""Which special rules does the count 139 depend on? Switch each off."""
import generate as G
from generate import *
B=[b for b in bases() if all(not(b[0][next(iter(x-{0}))]==1 and len(adjof(*b)[next(iter(x-{0}))])==1) for x in b[1] if 0 in x)]
def run():
    r={}
    for n,e in B:
        for al,md in decorate(n,e): r[key(n,e,al,md)]=1
    return set(r)
base=run(); print('all rules',len(base))
no,pe,dt=G.node_ok,G.pairE8,G.dtype_ok
def show(name):
    r=run(); print(f'{name:75s} {len(r):4d}  new {len(r-base)}  lost {len(base-r)}')
    for k in list(r-base)[:6]:
        def s(t): return ' '.join([(f"{t[0][0] or 'E8'}"+('' if t[0][1] in('-',('e',8)) else ':'+t[0][1][0]+str(t[0][1][1])))]+['('+s(c)+')' if len(t[2])>1 else s(c) for c in t[2]])
        print('        ',s(k))
G.dtype_ok=lambda *a:True; show('without: branched -2 rule (1605.08045, 4.5)'); G.dtype_ok=dt
G.pairE8=lambda a,b: pe(a,b) or {a,b}=={('su',2),('so',13)}; show('without: so13+su2 forbidden next to an empty -1'); G.pairE8=pe
def f(n,a,nb):
    if a is None and n==2: return not(any(b not in(('su',2),('sp',1)) for _,b,_ in nb if b) or sum(b is not None for _,b,_ in nb)>1)
    return no(n,a,nb)
G.node_ok=f; show('without: adjacent empty -2 curves meet no algebra'); 
def f(n,a,nb):
    if a==('su',2) and n==2 and any(b and b[0]=='so' for _,b,_ in nb): return no(n,a,[x for x in nb if x[1] is not None])
    return no(n,a,nb)
G.node_ok=f; show('without: `2 2:su2 2:so7` forbidden')
def f(n,a,nb): return no(n,a,[x for x in nb if x[1] is not None or x[0]!=2]) if a and a[0] in('su','sp') and (a in(('su',2),('sp',1))) else no(n,a,nb)
G.node_ok=f; show('without: empty -2 neighbour uses half a hypermultiplet')
def f(n,a,nb): return True if a is None and n==1 and not any(b and b[0]=='sp' for _,b,_ in nb) and not any(b==('e',8) for _,b,_ in nb) else no(n,a,nb)
G.node_ok=f; show('without: E8 gauging condition on empty -1 curves (away from e8)')
