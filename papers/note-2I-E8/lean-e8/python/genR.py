import pickle,numpy as np
from fractions import Fraction as Q
from math import lcm
out,roots,T,gens,pos=pickle.load(open('all16.pkl','rb')); D=pickle.load(open('D9.pkl','rb')); n=248
exec(open('gen16.py').read().split("def tree")[0].split("n=248\n",1)[1])
exec("def tree"+open('gen16.py').read().split("def tree")[1].split("ints=")[0])
W=[sum(int(x)*20**i for i,x in enumerate(r)) for r in roots]+[0]*8
H=np.array([[np.einsum('kl,lk->k',T[240+b],T[240+a]) for b in range(8)] for a in range(8)]).astype(object)
# arithmetic in Q(th), th=a^2-a^3, th^2=1-th ; element (p,q)=p+q th = (p,0,q,-q)
mt=lambda x,y:(x[0]*y[0]+x[1]*y[1], x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
sb=lambda x,y:(x[0]-y[0],x[1]-y[1])
def iv(x):
    N=x[0]*x[0]-x[0]*x[1]-x[1]*x[1]; return (Q(x[0]-x[1])/N,Q(-x[1])/N)
F=open('proj/E8Hom/RData.lean','w')
F.write('import E8Hom.Dat\nnamespace E8Hom\n/-- A generic integral weight: Σ rₐ 20ᵃ. -/\ndef WT : Tr Int := '+tree(W)+'\n')
for q,Cp,Cn in ((1,(-3,14),(-17,-14)),(6,(-17,-14),(-3,14))):
    o=D[q]; e=(2*o['w'])%10
    M=[[None]*8 for _ in range(8)]
    for a in range(8):
        for b in range(8):
            v=60*(H[a,b][:,None]*red[e]).sum(0)-np.array([Cn[0],0,Cn[1],-Cn[1]],dtype=object)*H[a,b].sum()
            assert v[1]==0 and v[3]==-v[2]; M[a][b]=(Q(int(v[0])),Q(int(v[2])))
    A=[M[i]+[(Q(int(i==j)),Q(0)) for j in range(8)] for i in range(8)]
    for c in range(8):
        p=next(r for r in range(c,8) if A[r][c]!=(0,0)); A[c],A[p]=A[p],A[c]; iq=iv(A[c][c]); A[c]=[mt(iq,x) for x in A[c]]
        for r in range(8):
            if r!=c: f=A[r][c]; A[r]=[sb(x,mt(f,y)) for x,y in zip(A[r],A[c])]
    I=[row[8:] for row in A]; dd=1
    for row in I:
        for x in row: dd=lcm(dd,x[0].denominator,x[1].denominator)
    z=lambda x:f'⟨{int(x[0]*dd)},0,{int(x[1]*dd)},{-int(x[1]*dd)}⟩'
    r0={1:103,6:59}[q]
    F.write(f'def ni{q} : List (List ZA) := ['+',\n  '.join('['+', '.join(z(x) for x in row)+']' for row in I)+f']\ndef dd{q} : Nat := {dd}\n')
    zz=lambda c:f'⟨{c[0]},0,{c[1]},{-c[1]}⟩'
    F.write(f'def cp{q} : ZA := {zz(Cp)}\ndef cm{q} : ZA := {zz(Cn)}\ndef r{q} : Nat := {r0}\n'); print(q,'dd',dd)
F.write('end E8Hom\n')
