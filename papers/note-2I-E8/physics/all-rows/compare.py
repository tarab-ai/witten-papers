import re,pickle,sys
from collections import defaultdict,Counter
from fractions import Fraction as Q
from parse import items
from theories import load
from dims import h
T=load()
DIG=[((i[2]+i[3])/2,i[1],int(i[4]),i[0]) for i in items if 60<=i[0]<=71 and re.fullmatch(r'\d',i[4]) and abs(i[5]-7.1)<.3]
dimg={'e6':78,'e7':133,'e8':248,'f4':52,'g2':14}
def V(a):
    if a is None: return 0
    n=int(a[2:]) if a[:2] in('su','so','sp') else 0
    return n*n-1 if a[:2]=='su' else n*(n-1)//2 if a[:2]=='so' else n*(2*n+1) if a[:2]=='sp' else dimg[a]
def Hc(a,n):
    """dimension of all charged hypermultiplets of algebra a on a curve of self-intersection -n"""
    if a is None or a=='e8': return Q(0)
    k=int(a[2:]) if a[:2] in('su','so','sp') else 0
    if a[:2]=='su':
        if n==2: return Q(2*k*k)
        if n==3 and k==3: return Q(0)
        if n==1 and k==3: return Q(36)
    if a[:2]=='sp' and n==1: return Q((8+2*k)*2*k)
    if a=='g2': return Q(7*(10-3*n))
    if a=='f4': return Q(26*(5-n))
    if a=='e6': return Q(27*(6-n))
    if a=='e7': return Q(56*(8-n),2)
    if a[:2]=='so':
        if k==7: return Q(7*(3-n)+8*2*(4-n))
        if k==8: return Q(24*(4-n))
        sp={9:16,10:16,11:16,12:16,13:32}[k]
        return Q(k*(k-4-n)+sp*(4-n))
    raise ValueError((a,n))
def shared(a,b):
    s=sorted([a,b]); k=lambda x:int(x[2:])
    if a[:2]=='su' and b[:2]=='su': return Q(k(a)*k(b))
    if set(s)=={'g2','su2'}: return Q(7)
    if set(s)=={'so7','su2'}: return Q(8)
    p=[x for x in s if x[:2]=='sp']
    if p:
        o=[x for x in s if x[:2]!='sp'][0]; kp=k(p[0])
        if o=='g2': return Q(7*kp)
        if o in('so7','so8'): return Q(8*kp)
        if o[:2]=='so': return Q(k(o)*kp)
        if o[:2]=='su': return Q(2*kp*k(o))
    raise ValueError((a,b))
def build(t):
    """tree: nodes (curve n, algebra), edges; e8 node excluded from the count except extra E-strings"""
    base=[[c,None] for x,c in t['cur']]; xs=[x for x,c in t['cur']]; edges=[(i,i+1) for i in range(len(base)-1)]
    nodes=base; st=defaultdict(list)
    for x,y,c,p in DIG:
        if p==t['page']:
            for i,xb in enumerate(xs):
                if abs(x-xb)<1.6 and i>=0:
                    if 14<t['y']-y<60: st[i,'u'].append((y,c))
                    if 5<y-t['y']<30: st[i,'d'].append((y,c))
    pos={}
    for (i,s),l in st.items():
        l=sorted(l,reverse=(s=='u')); last=i; ypr=t['y']
        for y,c in l:
            if abs(y-ypr)>20 : break
            nodes.append([c,None]); edges.append((last,len(nodes)-1)); last=len(nodes)-1; pos[last]=(xs[i],y); ypr=y
    bad=[]
    for x,y,a in t['algs']:
        i=min(range(len(xs)),key=lambda j:abs(xs[j]-x))
        if abs(xs[i]-x)<7 and 8<=t['y']-y<=16: nodes[i][1]=a; continue
        for j,(xx,yy) in pos.items():
            if abs(xx-x)<7 and 6<=yy-y<=11 and t['y']-y<45: nodes[j][1]=a
    return nodes,edges,len(xs)-1
def value(nodes,edges,e):
    nT=0; H=Q(0); W=0; warn=[]
    for i,(n,a) in enumerate(nodes):
        if a=='e8': nT+=12-n; continue
        nT+=1; H+=Hc(a,n); W+=V(a)
        if a is None and n==2:
            nb=[nodes[y if x==i else x][1] for x,y in edges if i in(x,y)]
            if not any(z and (z=='su2' or z=='sp1') for z in nb): H+=1
        if a is None and n>2: warn.append(('empty',n))
    for x,y in edges:
        a,b=nodes[x][1],nodes[y][1]
        if a and b: H-=shared(a,b)
    return 29*nT+H-W,nT,warn
def det(nodes,edges,keep):
    import numpy as np
    k=sorted(keep); 
    if not k: return 1
    M=np.zeros((len(k),)*2)
    for i,x in enumerate(k): M[i,i]=nodes[x][0]
    for x,y in edges:
        if x in keep and y in keep: M[k.index(x),k.index(y)]=M[k.index(y),k.index(x)]=-1
    return round(np.linalg.det(M))
def show(nodes,edges,e):
    s=' '.join(f"{c}{':'+a if a else ''}" for c,a in nodes[:e+1])
    if len(nodes)>e+1: s+='  + '+' '.join(f"{c}{':'+a if a else ''}" for c,a in nodes[e+1:])+' at '+str([x for x,y in edges[e:] if x<=e])
    return s
CONST=None
def hom_value(x): return (h(x['m'])-Q(x['c'],4))%30
from homs import all_homs
HM=all_homs(); u={}
for x in HM: u.setdefault((x['levi'],tuple(x['m']),x['c'],tuple(x['cent']),x['u1']),x)
HM=list(u.values())
nm=lambda x:'×'.join(sorted([t for t,_ in x['cent']]+['U(1)']*x['u1'])) or '∅'
def tn(t):
    a,b=t['head'].split('|'); a=a.replace(':','').strip(); s=b.split()
    out=[]
    for f in a.split('×'):
        if f in('G','F','E'): out.append(f+s.pop(0))
        else: out.append(f)
    return '×'.join(sorted(out))
if __name__=='__main__':
    ref=[x for x in HM if x['cent']==[('SU(2)',10.0)]][0]; k0=(178-hom_value(ref))%30
    rows=defaultdict(lambda:[[],[]])
    for x in HM: rows[nm(x)][0].append(((hom_value(x)+k0)%30,x))
    for k,t in enumerate(T):
        N=build(t); v,nT,w=value(*N); keep=set(range(len(N[0])))-{N[2]}
        assert v.denominator==1,(k,v)
        rows[tn(t)][1].append((int(v),k,show(*N),w,det(N[0],N[1],keep)))
    good=bad=0
    print('maps',len(HM),'theories',len(T))
    for r in sorted(rows,key=lambda r:(r.count('×'),r)):
        a,b=rows[r]; ca=Counter(v for v,_ in a); cb=Counter(Q(v%30) for v,*_ in b); m=ca&cb; n=sum(m.values()); good+=n
        ok=ca==cb; print(f"{'ok ' if ok else 'DIFF'} {r:22s} maps {len(a):2d} theories {len(b):2d} matched {n:2d}")
        if not ok:
            for v,c in (ca-cb).items(): print('      map without theory   ',v,c,[(x['levi'],x['rep'],x['cent']) for q,x in a if q==v][:3])
            for v,c in (cb-ca).items(): print('      theory without map   ',v,c,[(z[0],z[1],z[2],z[3]) for z in b if z[0]%30==v])
    print('matched',good)
    print('contraction not 1 or warnings:',[(z[1],z[2],z[3],z[4]) for r in rows.values() for z in r[1] if z[3] or z[4]!=1])
