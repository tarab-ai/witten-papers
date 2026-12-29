# All homomorphisms with 4-dimensional centraliser and Levi of rank 6, against the SU(2)xU(1) row of 1811.04921. Needs numpy.
import itertools, numpy as np, sys
from fractions import Fraction as Q
from collections import defaultdict
from dims import F,cl,chars,names,cj,h,H,Tq
# E8 roots, Bourbaki simple roots (doubled coordinates)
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
orth=['1','3',"3'",'4','5']; symp=['2',"2'","4'",'6']
def wts(rep):
    o=[]
    for r in rep:
        m,n=irr[r]; o+=[(a,b) for a in range(-m,m+1,2) for b in range(-n,n+1,2)]
    return sorted(o,reverse=True)
def reps(n,pool):
    def go(n,p):
        if n==0: yield (); return
        for i,x in enumerate(p):
            if dim[x]<=n:
                for r in go(n-dim[x],p[i:]): yield (x,)+r
    return list(go(n,pool))
def comps(nodes):
    nodes=set(nodes); out=[]
    while nodes:
        st=[nodes.pop()]; c=[st[0]]
        while st:
            x=st.pop()
            for y in list(nodes):
                if G[x,y]: nodes.remove(y); st.append(y); c.append(y)
        out.append(c)
    return out
def order(c):
    """A_n: path order; D_n: [tail..., branch, leg, leg]; else None"""
    nb={x:[y for y in c if G[x,y]==-1] for x in c}
    br=[x for x in c if len(nb[x])==3]
    if not br:
        e=[x for x in c if len(nb[x])<=1][0]; p=[e]
        while len(p)<len(c): p.append([y for y in nb[p[-1]] if y not in p][0])
        return 'A',p
    legs=[y for y in nb[br[0]] if len(nb[y])==1]
    if len(legs)<2: return None,None
    l=legs[:2]; rest=[y for y in nb[br[0]] if y not in l][0]; t=[rest]
    while True:
        z=[y for y in nb[t[-1]] if y not in t and y!=br[0]]
        if not z: break
        t.append(z[0])
    return 'D',t[::-1]+[br[0]]+l
def factor(c):
    """list of (label, {node:(a,b)})"""
    k,p=order(c); n=len(p); o=[]
    if k=='A':
        for r in reps(n+1,orth+symp):
            w=wts(r); o.append(('+'.join(r),{x:(w[i][0]-w[i+1][0],w[i][1]-w[i+1][1]) for i,x in enumerate(p)}))
    elif k=='D':
        for r in reps(2*n,orth+symp):
            if any(r.count(s)%2 for s in symp): continue
            w=wts(r)[:n]
            for sg in ((1,-1) if '1' not in r and all(dim[x]%2==0 for x in r) else (1,)):
                w2=w[:-1]+[(sg*w[-1][0],sg*w[-1][1])]
                d={x:(w2[i][0]-w2[i+1][0],w2[i][1]-w2[i+1][1]) for i,x in enumerate(p[:-1])}
                d[p[-1]]=(w2[-2][0]+w2[-1][0],w2[-2][1]+w2[-1][1]); o.append(('so:'+'+'.join(r)+('-' if sg<0 else ''),d))
    return o
D=[{n:chars(x)[n] for n in names} for k,x in cl]
def mults(w1,w2):
    a=coef@w1; b=coef@w2; cnt=defaultdict(int); cnt[(0,0)]+=8
    for x,y in zip(a,b): cnt[(int(x),int(y))]+=1
    # highest-weight decomposition under SL2 x SL2'
    L=defaultdict(int)
    for (x,y),c in cnt.items():
        if x>=0 and y>=0:
            m=cnt[(x,y)]-cnt.get((x+2,y),0)-cnt.get((x,y+2),0)+cnt.get((x+2,y+2),0)
            if m: L[(x,y)]=m
    chi=[]
    for k,x in cl:
        y=cj(x); s=F(0)
        def sy(z,n):
            p,q=F(1),z
            for _ in range(n): p,q=q,z*q-p
            return p
        for (i,j),m in L.items(): s=s+m*(sy(x,i)*sy(y,j))
        chi.append(s)
    res=[]
    for n in names:
        s=F(0)
        for (k,_),c,d in zip(cl,chi,D): s=s+k*(c*d[n])
        # identity
        s=s+248*dim[n]; assert s.b==0; res.append(int(s.a/120))
    return res
def homs(rank):
    seen={}
    for nodes in itertools.combinations(range(8),rank):
        cs=comps(nodes); 
        if any(order(c)[0] is None for c in cs): continue
        inv=np.linalg.inv(G[np.ix_(nodes,nodes)].astype(float))
        typ=tuple(sorted(order(c)[0]+str(len(c)) for c in cs))
        for ch in itertools.product(*[factor(c) for c in cs]):
            d={}
            for l,x in ch: d.update(x)
            g=np.array([d[x] for x in nodes],float); cc=inv@g      # w=sum cc_j coroot_j
            full=np.rint(G[:,nodes]@cc).astype(int); 
            if abs(G[:,nodes]@cc-full).max()>1e-6: continue
            w1,w2=full[:,0],full[:,1]
            n1=int(round(cc[:,0]@g[:,0])); n2=int(round(cc[:,1]@g[:,1]))
            c=(n1//2+49*(n2//2))%120
            yield typ,tuple(l for l,_ in ch),tuple(w1),tuple(w2),c
k0=None
def value(m,c): return (h(m)-Q(c,4))%30
i,n,m,c=[x for x in H if x[0]==10][0]; k0=(178-value(m,c))%30
if __name__=='__main__':
    cache={}; found=defaultdict(set)
    for typ,lab,w1,w2,c in homs(6):
        if (w1,w2) not in cache: cache[w1,w2]=mults(np.array(w1),np.array(w2))
        m=cache[w1,w2]
        if m[0]==4: found[(tuple(m),c)].add((typ,lab))
    print('invariant sets (248-multiplicities, c) with 4-dim centraliser, Levi rank 6:',len(found))
    T=[('2 su2^3 2 1',6,7),('su2 su3 su2 (11)',6,8),('su3 so9',8,-44),('so9 su3',10,-96),('e6 su3',10,-93),('1 e7 1 su2g2',12,-147),('e7 1 2 su2g2',12,-147),('NEW su2 so7 1 g2 su2',7,8+16-8-3-21-9)]
    for t,a,b in T: print('  theory',t,29*a+b,(29*a+b)%30)
    for (m,c),s in sorted(found.items(),key=lambda z:(value(list(z[0][0]),z[0][1])+k0)%30):
        print((value(list(m),c)+k0)%30,m,'c',c,sorted(s)[:3],len(s))
