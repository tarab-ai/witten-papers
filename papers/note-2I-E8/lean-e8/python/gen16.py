import pickle,numpy as np
from math import gcd
from fractions import Fraction as Q
out,roots,T,gens,pos=pickle.load(open('all16.pkl','rb')); n=248
red=[];v=[1,0,0,0]
for k in range(10): red.append(v); v=[-v[3],v[0]+v[3],v[1]-v[3],v[2]+v[3]]
red=np.array(red,dtype=object)
MU=np.zeros((4,4,4),dtype=object)
for i in range(4):
    for j in range(4): MU[i,j]=red[i+j]
mul=lambda x,y:np.einsum('...i,...j,ijk->...k',x,y,MU)
def tree(vals,depth=8,pre=0,bit=0):
    if bit==depth: return f'.l {vals[pre]}' if pre<len(vals) else '.e'
    return f'.n ({tree(vals,depth,pre,bit+1)}) ({tree(vals,depth,pre+(1<<bit),bit+1)})'
ints=lambda l:'['+','.join(f'({k},{c})' for k,c in l)+']'
col=lambda M:[ints([(int(k),int(M[k,j])) for k in np.nonzero(M[:,j])[0]]) for j in range(n)]
zav=lambda v:'['+','.join(f'({k},⟨{v[k][0]},{v[k][1]},{v[k][2]},{v[k][3]}⟩)' for k in range(n) if any(v[k]))+']'
nzT=[(i,j,k,int(T[i,j,k])) for i,j,k in zip(*np.nonzero(T))]
def brA(x,y):
    r=np.zeros((n,4),dtype=object)
    for i,j,k,c in nzT:
        if any(x[i]) and any(y[j]): r[k]+=c*mul(x[i],y[j])
    return r
s0=((0,4),(1,0)); g0=((4,1),(0,4)); m2=lambda x,y:tuple(tuple(sum(x[i][k]*y[k][j] for k in range(2))%5 for j in range(2)) for i in range(2))
sel=['E7 1','E6A1 11','E6A1 12','D5A2 1+4+5 1',"D5A2 3+3'+4 1",'A4A2A1 11','A4A2A1 12','A4A3 4','A4A3 4p']
C=2*np.eye(8,dtype=int)
for i,j in [(0,2),(2,3),(1,3),(3,4),(4,5),(5,6),(6,7)]: C[i,j]=C[j,i]=-1
Ci=np.rint(np.linalg.inv(C)).astype(int)
prim=lambda v:(lambda g:v//g)(gcd(*[int(x) for x in v.flatten()]))
D=[o for nm in sel for o in out if o['nm']==nm]
for q,o in enumerate(D):
    U,S,w=o['U'].astype(object),o['S'].astype(object),o['w']%10
    pw=red[w]; pm=red[(10-w)%10]
    app=lambda M,v:M.dot(v)
    sf=lambda v:app(S,mul(pm,v)); gf=lambda v:mul(pw,app(U,v))
    def avg(v):
        G={((1,0),(0,1)):v}; todo=[((1,0),(0,1))]
        while todo:
            x=todo.pop()
            for y,f in ((s0,sf),(g0,gf)):
                z=m2(y,x)
                if z not in G: G[z]=f(G[x]); todo.append(z)
        assert len(G)==120; return sum(G.values())
    lay=np.array([r[o['node']] for r in roots]+[0]*8)
    e=f=None
    for k in range(1,7):
        for j in [i for i in range(n) if lay[i]==k]:
            v=np.zeros((n,4),dtype=object); v[j][0]=1; a=avg(v)
            if any(a.flatten()): e=prim(a); break
        if e is not None: break
    for j in [i for i in range(n) if lay[i]==-k]:
        v=np.zeros((n,4),dtype=object); v[j][0]=1; a=avg(v)
        if any(a.flatten()): f=prim(a); break
    cw=Ci[o['node']]   # coweight: pairing 1 with deleted node
    assert all(2*x%k==0 for x in cw) or True
    hq=[Q(2*int(x),k) for x in cw]; assert all(x.denominator==1 for x in hq),(o['nm'],k,hq)
    h=np.zeros((n,4),dtype=object)
    for a in range(8): h[240+a][0]=int(hq[a])
    assert (sf(e)==e).all() and (gf(e)==e).all() and (sf(f)==f).all() and (sf(h)==h).all() and (gf(h)==h).all()
    assert (brA(h,e)==2*e).all() and (brA(h,f)==-2*f).all()
    b=brA(e,f); a0=next(240+a for a in range(8) if h[240+a][0]); N=[Q(int(x),int(h[a0][0])) for x in b[a0]]
    # scale f so that [e,f] = integer * h : multiply by conjugate product
    al=[np.exp(1j*np.pi*t/5) for t in (1,3,7,9)]
    M=np.array([[sum(int(red[(i+j)%10][c])*0 for c in [0]) for j in range(4)] for i in range(4)],dtype=object)
    den=1
    for x in N: den=den*x.denominator//gcd(den,x.denominator)
    Nz=np.array([int(x*den) for x in N],dtype=object)
    L=np.array([mul(red[i],Nz) for i in range(4)],dtype=object).T  # L x = N*x
    import sympy
    sol=sympy.Matrix(L.tolist()).LUsolve(sympy.Matrix([1,0,0,0])); dd=sympy.ilcm(*[x.q for x in sol]); inv=np.array([int(x*dd) for x in sol],dtype=object)
    f=prim(mul(np.array([inv]*n,dtype=object),f)); b=brA(e,f); N=Q(int(b[a0][0]),int(h[a0][0])); f=f*N.denominator; b=b*N.denominator; N=N*N.denominator; assert (b==int(N)*h).all(); N=int(N)
    hh=sum(int((np.array(r)@C@h[240:,0]))**2 for r in roots)
    p=o['trD'][1]; assert p[1]==0 and p[3]==-p[2]
    o.update(q=q,hh=hh,p=p[0],qq=p[2])
    E=lambda v:ints([(int(i),int(v[i])) for i in np.nonzero(v)[0]])
    with open(f'proj/E8Hom/D{q}.lean','w') as F:
        F.write(f'import E8Hom.Dat\n/-! {o["nm"]} -/\nnamespace E8Hom\ndef d{q} : Dat where\n  UT := {tree(col(o["U"]))}\n  ST := {tree(col(o["S"]))}\n  wT := {tree([int(x) for x in w])}\n  E1 := {E(o["E1"])}\n  E2 := {E(o["E2"])}\n  h := {zav(h)}\n  e := {zav(e)}\n  f := {zav(f)}\n  N := {N}\n  hh := {hh}\n  p := {p[0]}\n  q := {p[2]}\nend E8Hom\n')
    print(q,o['nm'],'layer',k,'nnz e,f',sum(any(x) for x in e),sum(any(x) for x in f),'N',N,'max',max(abs(int(x)) for x in np.concatenate([e,f]).flatten()),'hh/120',hh/120,'trace',p[0],p[2],flush=True)
pickle.dump(D,open('D9.pkl','wb'))
