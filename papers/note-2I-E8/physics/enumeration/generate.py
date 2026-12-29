"""All diagrams `tree of curves` + e8 curve that contract with total drop 6, from the rules only. Never reads the published list.
Bases: every sequence of blow-ups of the e8 curve; a branch is cut only when a curve other than e8 is forced to carry e8 (monotone under blow-up).
Algebras: anomaly cancellation, matter shared by neighbours, E8 / SU(2) gauging (1811.04921, 2.8, 2.11 and l.900-930), the extra rules for
empty -2 curves (Morrison-Rudelius 1605.08045, section 4)."""
import sys,itertools
K=6
class Base:
    def __init__(s,n,e): s.n=n; s.e=e          # n[0]= drop of the e8 curve; n[i]>0; e=set of frozensets
def canon(lab,adj,r=0,p=None): return (lab[r],tuple(sorted((canon(lab,adj,c,r) for c in adj[r] if c!=p),key=repr)))
def adjof(n,e):
    a={i:[] for i in range(len(n))}
    for x in e:
        i,j=x; a[i].append(j); a[j].append(i)
    return a
def orders(n,adj):
    f=[0]*len(n); g=[0]*len(n); f[0]=4; g[0]=5; ch=True
    while ch:
        ch=False
        for i in range(1,len(n)):
            for v,w in((f,4),(g,6)):
                m=max(0,-(-(w*(n[i]-2)+sum(v[j] for j in adj[i]))//n[i]))
                if m>v[i]: v[i]=m; ch=True
            if f[i]>=4 and g[i]>=5: return None
    return f,g
def bases(log=False):
    start=([0],frozenset()); seen={canon([0],{0:[]})}; todo=[start]; good=[]; steps=0
    while todo:
        n,e=todo.pop(); adj=adjof(n,e); o=orders(n,adj)
        if o is None: continue
        steps+=1; f,g=o
        bad=[x for x in e if sum(f[i] for i in x)>=4 and sum(g[i] for i in x)>=6]
        def pt(x):
            m=list(n); k=len(m); m.append(1)
            for i in x: m[i]+=1
            return m,frozenset((e-{x})|{frozenset((i,k)) for i in x}) if len(x)==2 else frozenset(e|{frozenset((next(iter(x)),k))})
        if bad: new=[pt(bad[0])]                                   # a non-minimal point must be blown up
        else:
            good.append((n,e)); new=[pt(frozenset((i,))) for i in range(len(n))]+[pt(x) for x in e]
        for m,d in new:
            if m[0]>K: continue
            c=canon(m,adjof(m,d))
            if c in seen: continue
            seen.add(c); todo.append((m,d))
        if log and steps%5000==0: print(steps,len(todo),len(good),max(len(x[0]) for x in good),file=sys.stderr)
    return good
# ---- algebras: (family, k). so(N), sp(k), su(k), g2,f4,e6,e7, None=empty
DIM_E={('g',2),('f',4),('e',6),('e',7)}
CAP=dict(su=16,so=24,sp=10)
def algs(n):
    A=[]
    if n<=2: A.append(None)
    if n==1: A+=[('sp',k) for k in range(1,CAP['sp']+1)]+[('su',k) for k in range(3,CAP['su']+1)]
    if n==2: A+=[('su',k) for k in range(2,CAP['su']+1)]
    if n==3: A.append(('su',3))
    if n<=3: A+=[('g',2),('so',7)]
    if n<=4: A+=[('so',N) for N in range(8,13)]
    if n in(2,4): A.append(('so',13))
    if n==4: A+=[('so',N) for N in range(14,CAP['so']+1)]
    if n<=5: A.append(('f',4))
    if n<=6: A.append(('e',6))
    if n<=8: A.append(('e',7))
    return A
su=lambda k:('su',k); so=lambda k:('so',k); g2=('g',2); f4=('f',4); e6=('e',6); e7=('e',7)
# commutant in e8 of each index-one subalgebra, and which algebras have an index-one embedding in it
def inE8(a):
    if a is None: return True
    return a in(g2,f4,e6,e7) or a[0]=='su' and a[1]<=9 or a[0]=='so' and a[1]<=16
def pairE8(a,b):
    if a is None or b is None: return inE8(a) and inE8(b)
    if not(inE8(a) and inE8(b)): return False
    r=lambda x:{g2:0,f4:1,e6:2,e7:3}.get(x,-1)
    def sub(b,C):
        """index-one b in algebra C"""
        if C is None: return False
        if C[0]=='so': return b[0]=='so' and b[1]<=C[1] or b[0]=='su' and (2*b[1]<=C[1] or b[1]==4 and C[1]>=6) or b==g2 and C[1]>=7
        if C[0]=='su': return b[0]=='su' and b[1]<=C[1]
        if C==g2: return b in(su(2),su(3),g2)
        if C==f4: return b in(su(2),su(3),su(4),g2) or b[0]=='so' and b[1]<=9 or b==f4
        if C==e6: return b[0]=='su' and b[1]<=6 or b[0]=='so' and b[1]<=10 or b in(g2,f4,e6)
        if C==e7: return b[0]=='su' and b[1]<=8 or b[0]=='so' and b[1]<=12 or b in(g2,f4,e6,e7)
    def com(a):
        if a[0]=='su': return {2:e7,3:e6,4:so(10),5:su(5),6:su(3),7:su(2),8:su(2),9:None}[a[1]]
        if a[0]=='so': n=16-a[1]; return so(n) if n>=5 else su(2) if n==4 else None      # so(13): su2 only as SO(3), index 2 -> excluded
        return {g2:f4,f4:g2,e6:su(3),e7:su(2)}[a]
    x=sub(b,com(a)); 
    return x
def shared(a,b):
    """list of (half-hypers of a's fundamental used up, what b loses), for adjacent nonempty curves; [] if forbidden. a before b symmetric handled by caller"""
def node_ok(n,a,nb):
    """nb: list of (n_j,alg_j,mode) neighbours. Matter of a sufficient for all neighbours (necessary and sufficient for the rules used)."""
    gn=[(m,b,t) for m,b,t in nb if b is not None]; emp2=sum(1 for m,b,t in nb if b is None and m==2)
    if a is None:
        if n==1:
            if len(gn)>2: return False
            if ('e',8) in [b for _,b,_ in gn]: return len(gn)==1
            if any(b[0]=='sp' for _,b,_ in gn): return False
            return True if not gn else inE8(gn[0][1]) if len(gn)==1 else pairE8(gn[0][1],gn[1][1])
        # empty -2: su2 gauging; adjacent empty -2 curves meet no algebra
        if any(b not in(('su',2),('sp',1)) for _,b,_ in gn) or len(gn)>1: return False
        return not(gn and emp2)
    if any(b==('e',8) for _,b,_ in gn): return False
    if emp2 and a not in(('su',2),('sp',1)): return False
    F,k=a
    if F in('f','e'): return not gn
    if F=='g': return all(b in(('su',2),) or b[0]=='sp' for _,b,_ in gn) and sum(1 if b[0]=='su' else b[1] for _,b,_ in gn)<=10-3*n
    if F=='sp':
        need=emp2
        for _,b,t in gn:
            if b[0]=='su': need+=2*b[1]*1
            elif b==g2: need+=7
            elif b[0]=='so': need+= 7 if (b[1]==7 and t=='v') else max(8,b[1])
            else: return False
        return need<=16+4*k
    if F=='su':
        if n==3: return not gn
        if k==2:                                   # 8 half-hypers, flavour so(7) acting on the spinor
            if any(b==g2 for _,b,_ in gn): return len(gn)==1 and emp2<=1
            if any(b[0]=='so' for _,b,_ in gn): return len(gn)==1 and emp2==0 and gn[0][1]==so(7)
        if any(b[0] not in('su','sp') for _,b,_ in gn): return False
        tot=2*k if n==2 else 12 if k==3 else k+8
        return 2*sum(b[1] if b[0]=='su' else 2*b[1] for _,b,_ in gn)+emp2<=2*tot
    if F=='so':
        if any(not(b[0]=='sp' or b==su(2) and k==7) for _,b,_ in gn): return False
        ks=[(b[1],t) if b[0]=='sp' else (1,'s') for _,b,t in gn]
        if k==7: return sum(x for x,t in ks if t=='v')<=3-n and sum(x for x,t in ks if t!='v')<=8-2*n
        if k==8:                                   # three types of 8, 4-n of each
            def pack(l,c): return not l or any(c[i]>=l[0] and pack(l[1:],[c[j]-(l[0] if j==i else 0) for j in range(3)]) for i in range(3))
            return pack(sorted((x for x,_ in ks),reverse=True),[4-n]*3)
        return sum(x for x,_ in ks)<=k-4-n
def dtype_ok(n,al,adj):
    """1605.08045 (4.5): an su2 on a -2 curve with two empty -2 neighbours: next su3 -> plateau at su3 (su4 excluded)"""
    for i in range(1,len(n)):
        if al[i]==su(2) and n[i]==2 and sum(al[j] is None and n[j]==2 for j in adj[i])==2:
            q=[i]; seen={i}
            for x in q:
                for y in adj[x]:
                    if y not in seen and al[y] and al[y][0]=='su' and n[y]==2: seen.add(y); q.append(y)
            if any(al[x][1]>3 for x in q): return False
    return True
def decorate(n,e):
    adj=adjof(n,e); order=[0]; par={0:None}
    for x in order:
        for y in adj[x]:
            if y not in par: par[y]=x; order.append(y)
    al={0:('e',8)}; mode={}; out=[]; f,g=orders(n,adj)
    kids=lambda i:[y for y in adj[i] if y!=par[i]]
    def nbs(i): return [(n[j] if j else 12,al[j],mode.get(frozenset((i,j)))) for j in adj[i] if j in al]
    def partial(i):
        """node i with the neighbours assigned so far: matter use only grows, so failure is final"""
        return i==0 or node_ok(n[i],al[i],nbs(i))
    def rec(t):
        if t==len(order):
            if all(al[j] is None for j in adj[0]) and dtype_ok(n,al,adj): out.append((dict(al),dict(mode)))
            return
        i=order[t]; p=par[i]
        for a in algs(n[i]):
            if p==0 and a is not None: continue
            al[i]=a; ms=[None]
            if al[p] and a and ((al[p][0]=='sp' and a==so(7)) or (a[0]=='sp' and al[p]==so(7))): ms=['s','v']
            for m in ms:
                mode[frozenset((i,p))]=m
                if partial(i) and partial(p): rec(t+1)
            del mode[frozenset((i,p))]; del al[i]
    rec(1); return out
def key(n,e,al,mode):
    adj=adjof(n,e)
    def c(r,p): return ((n[r] if r else 0,al[r] or '-'),mode.get(frozenset((r,p))) or '' if p is not None else '',tuple(sorted((c(x,r) for x in adj[r] if x!=p),key=repr)))
    return c(0,None)
def strip(n,e):
    """complete to drop K by simple -1 leaves on the e8 curve; the diagram is shown without leaves"""
    return K-n[0]
if __name__=='__main__':
    B=bases(True); print('bases with no forced blow-up left',len(B),'largest',max(len(x[0])-1 for x in B))
    B=[b for b in B if all(not(b[0][next(iter(x-{0}))]==1 and len(adjof(*b)[next(iter(x-{0}))])==1) for x in b[1] if 0 in x)]
    print('without isolated -1 leaves on e8',len(B))
    res={}
    for n,e in B:
        for al,mode in decorate(n,e): res[key(n,e,al,mode)]=(n,e,al,mode)
    print('diagrams',len(res)); mx={}
    for n,e,al,m in res.values():
        for a in al.values():
            if a: mx[a[0]]=max(mx.get(a[0],0),a[1])
    print('largest algebras used',mx,'caps',CAP)
    import pickle; pickle.dump(list(res.values()),open(sys.argv[1],'wb'))
