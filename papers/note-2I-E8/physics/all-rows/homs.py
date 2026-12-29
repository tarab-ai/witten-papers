"""All classes of homomorphisms SL(2,5)->E8 found from (Levi, irreducible rho in it). No input from the published table."""
import itertools, numpy as np, pickle
from fractions import Fraction as Q
from collections import defaultdict, Counter
from dims import F,cl,chars,names,cj,h
R=[]
for i,j in itertools.combinations(range(8),2):
    for a in(2,-2):
        for b in(2,-2):
            v=[0]*8; v[i]=a; v[j]=b; R.append(v)
for s in itertools.product((1,-1),repeat=8):
    if np.prod(s)==1: R.append(list(s))
R=np.array(R)
S=np.array([[1,-1,-1,-1,-1,-1,-1,1],[2,2,0,0,0,0,0,0],[-2,2,0,0,0,0,0,0],[0,-2,2,0,0,0,0,0],[0,0,-2,2,0,0,0,0],[0,0,0,-2,2,0,0,0],[0,0,0,0,-2,2,0,0],[0,0,0,0,0,-2,2,0]])
G=S@S.T//4
coef=np.rint(R@np.linalg.inv(S.astype(float))).astype(int)
irr={'1':(0,0),'2':(1,0),"2'":(0,1),'3':(2,0),"3'":(0,2),'4':(1,1),"4'":(3,0),'5':(4,0),'6':(5,0)}
dim={'1':1,'2':2,"2'":2,'3':3,"3'":3,'4':4,"4'":4,'5':5,'6':6}
def wts(rep):
    o=[]
    for r in rep:
        m,n=irr[r]; o+=[(a,b) for a in range(-m,m+1,2) for b in range(-n,n+1,2)]
    return sorted(o,reverse=True)
ip=lambda x,y:int(x@G@y)          # roots as coefficient vectors
def comps(B):
    left=list(range(len(B))); out=[]
    while left:
        st=[left.pop(0)]; c=[st[0]]
        while st:
            x=st.pop()
            for y in left[:]:
                if ip(B[x],B[y]): left.remove(y); st.append(y); c.append(y)
        out.append(c)
    return out
def shape(B,c):
    nb={x:[y for y in c if y!=x and ip(B[x],B[y])] for x in c}
    br=[x for x in c if len(nb[x])==3]
    if not br:
        e=[x for x in c if len(nb[x])<=1][0]; p=[e]
        while len(p)<len(c): p.append([y for y in nb[p[-1]] if y not in p][0])
        return 'A',p
    legs=[y for y in nb[br[0]] if len(nb[y])==1]
    if len(legs)<2: return 'E',c
    l=legs[:2]; t=[[y for y in nb[br[0]] if y not in l][0]]
    while True:
        z=[y for y in nb[t[-1]] if y not in t and y!=br[0]]
        if not z: break
        t.append(z[0])
    return 'D',t[::-1]+[br[0]]+l
OR=['1','3',"3'",'4','5']
def choices(B,c):
    """assignments of (a,b) weights to the simple roots in component c, for rho irreducible (finite centraliser)"""
    k,p=shape(B,c); n=len(p); o=[]
    if k=='A':
        for r in irr:
            if dim[r]==n+1:
                w=wts([r]); o.append((r,{x:(w[i][0]-w[i+1][0],w[i][1]-w[i+1][1]) for i,x in enumerate(p)}))
    elif k=='D':
        for z in range(1,6):
            for r in itertools.combinations(OR,z):
                if sum(dim[x] for x in r)!=2*n: continue
                w=wts(r)[:n]; d={x:(w[i][0]-w[i+1][0],w[i][1]-w[i+1][1]) for i,x in enumerate(p[:-1])}
                d[p[-1]]=(w[-2][0]+w[-1][0],w[-2][1]+w[-1][1]); o.append(('so'+'+'.join(r),d))
    else:                      # E6,E7,E8: through maximal-rank subsystems (Borel - de Siebenthal, iterated)
        sub=[B[x] for x in c]; res={}
        for lab,w1,w2 in viaE(sub): res.setdefault((w1,w2),lab)
        for (w1,w2),lab in res.items():
            d={x:(ip(B[x],np.array(w1)),ip(B[x],np.array(w2))) for x in c}; o.append((lab,d))
    return o
def highest(sub):
    M=np.array(sub); best=None
    P=np.linalg.pinv(M.astype(float))
    for r in coef:
        x=r@P
        if np.abs(x@M-r).max()<1e-6 and (x>-1e-6).all():
            if best is None or x.sum()>best[0]: best=(x.sum(),r,np.rint(x).astype(int))
    return best[1],best[2]
def solve(B,d):
    """w in the rational span of B (as coweight = combination of roots) with <b,w>=d"""
    M=np.array(B); g=M@G@M.T; c=np.linalg.solve(g.astype(float),np.array(d,float)); return c@M
def subsystems(sub):
    """bases of closed maximal-rank proper subsystems of an irreducible E-type system"""
    seen=set(); stack=[tuple(map(tuple,sub))]; out=[]
    while stack:
        cur=[np.array(x) for x in stack.pop()]
        for c in comps(cur):
            if len(c)==1 or shape(cur,c)[0]=='A': continue
            hr,mk=highest([cur[x] for x in c])
            for i,x in enumerate(c):
                if mk[i]>1:
                    nb=[cur[y] for y in range(len(cur)) if y!=x]+[-hr]; k=tuple(map(tuple,nb))
                    fs=frozenset(k)
                    if fs not in seen: seen.add(fs); out.append(nb); stack.append(k)
    return out
memo={}
def viaE(sub):
    key=tuple(map(tuple,sub))
    if key in memo: return memo[key]
    res=[]
    for nb in subsystems(sub):
        cs=comps(nb)
        if any(shape(nb,c)[0]=='E' for c in cs): continue
        for ch in itertools.product(*[choices(nb,c) for c in cs]):
            d={}
            for _,x in ch: d.update(x)
            w1=solve(nb,[d[i][0] for i in range(len(nb))]); w2=solve(nb,[d[i][1] for i in range(len(nb))])
            v=[]
            ok=True
            for w in (w1,w2):      # integrality on the root system of sub
                if np.abs(np.rint(w)-w).max()>1e-6: ok=False     # must be in the coroot lattice (simply connected group)
                v.append(np.rint(w).astype(int))
            if not ok: continue
            # finite centraliser inside the span of sub: no invariants
            M=np.array(sub); P=np.linalg.pinv(M.astype(float)); idx=[r for r in coef if np.abs(r@P@M-r).max()<1e-6]
            cnt=Counter((ip(r,v[0]),ip(r,v[1])) for r in idx); cnt[(0,0)]+=len(sub)
            if mult(cnt)[0]==0:
                a,b=canon(v[0],v[1],[np.array(x) for x in sub]); res.append(('+'.join(l for l,_ in ch),tuple(int(x) for x in a),tuple(int(x) for x in b)))
    memo[key]=res; return res
def canon(w1,w2,sim):
    """conjugate under the Weyl group of sim: w1 dominant, then w2 dominant for its stabiliser"""
    w1=np.array(w1); w2=np.array(w2)
    ch=True
    while ch:
        ch=False
        for s in sim:
            a,b=ip(s,w1),ip(s,w2)
            if a<0 or (a==0 and b<0): w1=w1-a*s; w2=w2-b*s; ch=True
    return w1,w2
D=[{n:chars(x)[n] for n in names} for k,x in cl]
def sy(z,n):
    p,q=F(1),z
    for _ in range(n): p,q=q,z*q-p
    return p
SY=[([sy(x,i) for i in range(30)],[sy(cj(x),i) for i in range(30)]) for k,x in cl]
def mult(cnt):
    L={}
    for (x,y) in list(cnt):
        if x>=0 and y>=0:
            m=cnt[(x,y)]-cnt.get((x+2,y),0)-cnt.get((x,y+2),0)+cnt.get((x+2,y+2),0)
            if m: L[(x,y)]=m
    for (x,y) in [(x+dx,y+dy) for x,y in list(cnt) for dx in(0,-2) for dy in(0,-2)]:
        if x>=0 and y>=0 and (x,y) not in L:
            m=cnt.get((x,y),0)-cnt.get((x+2,y),0)-cnt.get((x,y+2),0)+cnt.get((x+2,y+2),0)
            if m: L[(x,y)]=m
    tot=sum(m*(i+1)*(j+1) for (i,j),m in L.items()); assert tot==sum(cnt.values())
    chi=[]
    for a,b in SY:
        s=F(0)
        for (i,j),m in L.items(): s=s+m*(a[i]*b[j])
        chi.append(s)
    r=[]
    for n in names:
        s=F(tot*dim[n])
        for (k,_),c,d in zip(cl,chi,D): s=s+k*(c*d[n])
        assert s.b==0 and s.a%120==0 and s.a>=0; r.append(int(s.a//120))
    return r
def centraliser(L,w1,w2):
    """root system of the centraliser: weights of T=Z(L)^0 on the invariants of rho. returns list of (type, index)"""
    M=np.array(L).reshape(-1,8); 
    if len(M): g=M@G@M.T; P=np.linalg.inv(g.astype(float))
    sp=defaultdict(list)
    for r in coef:
        p=r-( (M@G@r)@P@M if len(M) else 0)
        sp[tuple(np.round(p*5040).astype(int))].append(r)
    roots=[]
    for p,rs in sp.items():
        if not any(p): continue
        m=mult(Counter((ip(r,w1),ip(r,w2)) for r in rs))[0]
        assert m in(0,1)
        if m: roots.append(np.array(p)/5040)
    # simple system
    if not roots: return [],0
    f=np.array([1.0,1.4142,1.7321,2.2361,2.6458,3.3166,3.6056,4.1231])
    pos=[r for r in roots if r@f>1e-9]; 
    key=lambda v:tuple(np.round(v,5)+0.0)
    ps={key(r) for r in pos}
    sim=[r for r in pos if not any(key(r-q) in ps for q in pos)]
    ipf=lambda x,y:float(x@G@y)
    left=list(range(len(sim))); out=[]
    while left:
        st=[left.pop(0)]; c=[st[0]]
        while st:
            x=st.pop()
            for y in left[:]:
                if abs(ipf(sim[x],sim[y]))>1e-6: left.remove(y); st.append(y); c.append(y)
        n=len(c); ln=[ipf(sim[x],sim[x]) for x in c]; lo=max(ln); sh=min(ln); nl=sum(abs(l-lo)<1e-6 for l in ln)
        # number of roots in the component
        Bc=np.array([sim[x] for x in c]); Pc=np.linalg.pinv(Bc); nr=sum(1 for r in roots if np.abs(r@Pc@Bc-r).max()<1e-6)
        rt=round(lo/sh)
        if rt==3: t='G2'
        elif rt==2: t='F4' if n==4 and nl==2 else ('Sp(2)' if n==2 else ('SO(%d)'%(2*n+1) if nl==n-1 else 'Sp(%d)'%n))
        else: t={n*(n+1):'SU(%d)'%(n+1)}.get(nr) or {72:'E6',126:'E7',240:'E8'}.get(nr) or 'SO(%d)'%(2*n)
        out.append((t,round(2/lo,6)))
    return sorted(out),len(roots)
def all_homs():
    I=np.eye(8,dtype=int); seen={}
    for rk in range(9):
        for nodes in itertools.combinations(range(8),rk):
            B=[I[i] for i in nodes]; cs=comps(B)
            typ='+'.join(sorted(shape(B,c)[0]+str(len(c)) for c in cs)) or '0'
            for ch in itertools.product(*[choices(B,c) for c in cs]):
                d={}
                for _,x in ch: d.update(x)
                if rk: w1=np.rint(solve(B,[d[i][0] for i in range(rk)])).astype(int); w2=np.rint(solve(B,[d[i][1] for i in range(rk)])).astype(int)
                else: w1=w2=np.zeros(8,int)
                for j,i in enumerate(range(rk)): assert ip(B[i],w1)==d[i][0] and ip(B[i],w2)==d[i][1],(typ,ch)
                a,b=canon(w1,w2,list(I)); k=(typ,tuple(a),tuple(b))
                if k in seen: continue
                m=mult(Counter([(ip(r,w1),ip(r,w2)) for r in coef]+[(0,0)]*8))
                ct,nr=centraliser(B,w1,w2); assert m[0]==nr+8-rk,(m[0],nr,rk)
                c=(ip(w1,w1)//2+49*(ip(w2,w2)//2))%120
                u=8-rk-sum({'SU':lambda n:n-1,'SO':lambda n:n//2,'Sp':lambda n:n}[t[:2]](int(t[3:-1])) if '(' in t else int(t[1:]) for t,_ in ct)
                seen[k]=dict(levi=typ,rep=[l for l,_ in ch],m=m,cent=ct,u1=u,c=c,w1=tuple(a),w2=tuple(b))
    return list(seen.values())
if __name__=='__main__':
    H=all_homs(); pickle.dump(H,open('homs.pkl','wb')); print('classes found',len(H))
    nm=lambda x:' x '.join([t for t,_ in x['cent']]+['U(1)']*x['u1']) or '0'
    C=Counter(nm(x) for x in H)
    for k,v in sorted(C.items(),key=lambda z:(z[0].count('x'),z[0])): print(f'{v:3d}  {k}')
