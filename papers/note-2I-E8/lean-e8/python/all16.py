# e8 with basis (240 roots, 8 h's); hom (5;3';2) of type A4A2A1
import numpy as np, itertools
from math import factorial
E=[(0,2),(2,3),(1,3),(3,4),(4,5),(5,6),(6,7)]
C=2*np.eye(8,dtype=int)
for i,j in E: C[i,j]=C[j,i]=-1
B=np.eye(8,dtype=int)            # bilinear form with B+B^T=C
for i,j in E: B[i,j]=-1
simp=[tuple(int(i==k) for i in range(8)) for k in range(8)]
pos=set(simp); new=list(simp)
while new:
    v=new.pop()
    for k in range(8):
        if np.array(v)@C[k]==-1:
            w=tuple(np.add(v,simp[k]).tolist())
            if w not in pos: pos.add(w); new.append(w)
pos=sorted(pos,key=lambda r:(sum(r),r)); roots=pos+[tuple(-x for x in r) for r in pos]
assert len(roots)==240
ix={r:i for i,r in enumerate(roots)}
eps=lambda r,s:(-1)**int(np.array(r)@B@np.array(s))
n=248
T=np.zeros((n,n,n),dtype=np.int64)  # T[i,j,k]: coefficient of k in [i,j]
for r in roots:
    i=ix[r]
    for a in range(8):
        m=int(np.array(r)@C[a]); T[240+a,i,i]=m; T[i,240+a,i]=-m
    for s in roots:
        t=tuple(np.add(r,s).tolist())
        if t in ix: T[i,ix[s],ix[t]]=eps(r,s)
        elif not any(t):
            for a in range(8): T[i,ix[s],240+a]=eps(r,s)*r[a]
ad=[T[i].T.copy() for i in range(n)]   # ad[i][k,j]
# Jacobi: ad z is a derivation for the 16 generators
gens=[ix[s] for s in simp]+[ix[tuple(-x for x in s)] for s in simp]
for z in gens:
    D=ad[z]
    L=np.einsum('ijk,lk->ijl',T,D); R=np.einsum('ai,ajl->ijl',D,T)+np.einsum('aj,ial->ijl',D,T)
    assert (L==R).all()
print('Jacobi ok (generators)')
from sympy import Matrix, Rational
from math import gcd
import pickle
neg=lambda r:tuple(-x for x in r); add=lambda *v:tuple(int(x) for x in np.sum(v,axis=0))
low6=neg((1,2,2,3,2,1,0,0)); low7=neg((2,2,3,4,3,2,1,0)); hi5=add(simp[0],simp[2],simp[2],simp[3],simp[3],simp[4],simp[1])
assert low6 in ix and low7 in ix and hi5 in ix
br=lambda x,y:np.einsum('i,j,ijk->k',x,y,T,optimize=True)
def vec(d):
    v=np.zeros(n,dtype=np.int64)
    for r,c in d: v[ix[r]]+=c
    return v
def hv(q):
    v=np.zeros(n,dtype=np.int64); v[240:]=q; return v
def chain(ch):   # S^d on an A_d chain
    d=len(ch); return ([(r,p+1) for p,r in enumerate(ch)],[(neg(r),(d-p)*eps(r,neg(r))) for p,r in enumerate(ch)])
def tens(ch):    # 2 x 2' on an A_3 chain: returns (E1,F1),(E2,F2)
    x,y,z=ch; p,q=add(x,y),add(y,z)
    E2=[(x,1),(z,1)]; F2=[(neg(r),eps(r,neg(r))) for r,_ in E2]
    for sg in (1,-1):
        E1=[(p,1),(q,sg)]; F1=[(neg(r),c*eps(r,neg(r))) for r,c in E1]
        if not br(vec(E1),vec(E2)).any() and not br(vec(E1),vec(F2)).any(): return (E1,F1),(E2,F2)
    raise 1
def build(parts):
    E={1:[],2:[]};F={1:[],2:[]}
    for kind,ch,g in parts:
        if kind=='c': e,f=chain(ch); E[g]+=e;F[g]+=f
        else:
            for g,(e,f) in zip((1,2),tens(ch)): E[g]+=e;F[g]+=f
    return E,F
s=simp
c=lambda ch,g:('c',ch,g)
homs=[]
for x in (1,2): homs.append((f"E7 {x}",7,[c([low7,s[0]],x),c([s[i] for i in (1,3,4,5,6)],1)]))
for x in (1,2):
    for y in (1,2): homs.append((f"E6A1 {x}{y}",6,[c([low6],x),c([s[i] for i in (0,2,3,4,5)],1),c([s[7]],y)]))
for y in (1,2): homs.append((f"D5A2 1+4+5 {y}",5,[c([s[0]],1),c([hi5],2),c([s[4],s[3],s[1]],1),c([s[6],s[7]],y)]))
for y in (1,2): homs.append((f"D5A2 3+3'+4 {y}",5,[c([s[0]],1),c([hi5],2),('t',[s[4],s[3],s[1]],0),c([s[6],s[7]],y)]))
for x in (1,2):
    for y in (1,2): homs.append((f"A4A2A1 {x}{y}",3,[c([s[i] for i in (4,5,6,7)],1),c([s[0],s[2]],x),c([s[1]],y)]))
homs.append(("A4A3 4",4,[c([s[i] for i in (0,2,3,1)],1),('t',[s[5],s[6],s[7]],0)]))
homs.append(("A4A3 4p",4,[c([s[i] for i in (0,2,3,1)],1),c([s[5],s[6],s[7]],1)]))
adv=lambda v:sum((int(v[i])*ad[i] for i in range(n) if v[i]),np.zeros((n,n),dtype=np.int64))
def exp(M):
    R=np.eye(n,dtype=np.int64); P=R.copy(); k=0
    while True:
        k+=1; P=P.dot(M)
        if not P.any(): return R.astype(np.int64),k
        q=factorial(k); Q=P//q; assert (Q*q==P).all(); R=R+Q
red=[];v=[1,0,0,0]
for k in range(10): red.append(v); v=[-v[3],v[0]+v[3],v[1]-v[3],v[2]+v[3]]
red=np.array(red)
I=np.eye(n,dtype=np.int64); out=[]
for nm,node,parts in homs:
    E,F=build(parts); E1,E2,F1,F2=map(vec,(E[1],E[2],F[1],F[2]))
    H1,H2=br(E1,F1),br(E2,F2); assert not H1[:240].any() and not H2[:240].any()
    for x in (E1,F1,H1):
        for y in (E2,F2,H2): assert not br(x,y).any()
    assert (br(H1,E1)==2*E1).all() and (br(H2,E2)==2*E2).all() and (br(H1,F1)==-2*F1).all()
    wt=lambda H:np.array([int(np.array(r)@C@H[240:]) for r in roots]+[0]*8)
    w=wt(H1)+3*wt(H2)
    U,dU=exp(adv(E1+E2)); Um,_=exp(adv(-E1-E2)); Y,_=exp(adv(F1+F2)); S=Um@Y@Um
    Z=S@S; assert (np.linalg.matrix_power(S@U,3)==Z).all()
    i,j=np.nonzero(S); assert (w[i]==-w[j]).all()
    # traces: D^k (coefficients in Z[a]), s, su, (su)^2
    trD=[tuple(red[(k*w)%10].sum(axis=0).tolist()) for k in range(10)]
    trs=int(np.diag(S)[w==0].sum()); assert not np.diag(S)[w!=0].any()
    SU=S@U; tsu,tsu2=int(np.trace(SU)),int(np.trace(SU@SU))
    # fixed vectors of SL2xSL2': kernel of ad E1,F1,E2,F2
    A=np.vstack([adv(x) for x in (E1,F1,E2,F2)])
    rk=np.linalg.matrix_rank(A.astype(float))
    print(f"{nm:14s} nil {dU} nnzU {np.count_nonzero(U)} S {np.count_nonzero(S)} max {abs(U).max()} |fix SL2xSL2|={n-rk} tr s,sg,(sg)^2 {trs},{tsu},{tsu2} trD1 {trD[1]} trD2 {trD[2]} tr z {trD[5][0]}",flush=True)
    out.append(dict(nm=nm,node=node,E1=E1,E2=E2,F1=F1,F2=F2,H1=H1,H2=H2,w=w,U=U,S=S,trD=trD,trs=trs,tsu=tsu,tsu2=tsu2,dU=dU))
pickle.dump((out,roots,T,[ix[s] for s in simp],pos),open('all16.pkl','wb'))
key=lambda o:(tuple(o['trD']),o['trs'],o['tsu'],o['tsu2'])
from collections import defaultdict
g=defaultdict(list)
for o in out: g[key(o)].append(o['nm'])
print(len(g)); [print(v) for v in g.values() if len(v)>1]
# class sizes: 1:1, z:1, s:30, sg(order6):20, (sg)^2:20, g^k: 12 each for k=1,3 (order10), 2,4 (order5)
for o in out:
    t=np.array(o['trD'][1])+np.array(o['trD'][3])+np.array(o['trD'][2])+np.array(o['trD'][4])
    assert not t[1:].any(); d=(248+o['trD'][5][0]+30*o['trs']+20*o['tsu']+20*o['tsu2']+12*t[0])/120; assert d==3,(o['nm'],d)
print('dim fixed = 3 for all')
