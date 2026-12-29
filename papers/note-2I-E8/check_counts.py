# fresh check: rank-one-centraliser classes of Hom(2I,E8). Nothing imported from the project.
from sympy import *
from itertools import combinations_with_replacement as cwr
s5=sqrt(5); g=(1+s5)/2; h=(1-s5)/2   # g'=h
# classes of 2I: order(size), 2cos(theta)=trace of Q
cl=[(1,2),(1,-2),(30,0),(20,1),(20,-1),(12,g),(12,-g),(12,h),(12,-h)]
sw=[0,1,2,3,4,7,8,5,6]
sq=[]; 
for n,t in cl: 
    v=simplify(t*t-2); sq.append([i for i,(m,u) in enumerate(cl) if simplify(u-v)==0][0])
cu=[]
for n,t in cl:
    v=simplify(t**3-3*t); cu.append([i for i,(m,u) in enumerate(cl) if simplify(u-v)==0][0])
R=lambda f:[radsimp(expand(x)) for x in f]
mul=lambda a,b:R([x*y for x,y in zip(a,b)]); add=lambda *a:R([sum(x) for x in zip(*a)]); neg=lambda a:[-x for x in a]
one=[Integer(1)]*9; Q=[sympify(t) for _,t in cl]
S=[one,Q]
for k in range(2,10): S.append(add(mul(S[-1],Q),neg(S[-2])))
gal=lambda a:[a[i] for i in sw]
ip=lambda a,b:simplify(sum(n*x*y for (n,_),x,y in zip(cl,a,b))/120)
irr={'1':one,'2':Q,"2'":gal(Q),'3':S[2],"3'":gal(S[2]),'4':mul(Q,gal(Q)),"4'":S[3],'5':S[4],'6':S[5]}
names=list(irr)
assert sum(irr[n][0]**2 for n in names)==120
assert all(ip(irr[a],irr[b])==(a==b) for a in names for b in names)
dec=lambda f:{n:ip(f,irr[n]) for n in names if ip(f,irr[n])!=0}
L2=lambda f:R([(f[i]**2-f[sq[i]])/2 for i in range(9)])
L3=lambda f:R([(f[i]**3-3*f[i]*f[sq[i]]+2*f[cu[i]])/6 for i in range(9)])
six=irr['6']; print('L2(6)=',dec(L2(six)),' L3(6)=',dec(L3(six)))
ad=lambda f:add(mul(f,f),neg(one))
for q in ['2',"2'"]:   # E6 > SU2xSU6: 78=(3,1)+(1,35)+(2,20); 27=(2,6)+(1,15)
    a=irr[q]; A=add(ad(a),ad(six),mul(a,L3(six))); V=add(mul(a,six),L2(six))
    print('E6 via',q,'+6: dim',A[0],'invariants',ip(A,one),' 27=',dec(V))
for q in ['3',"3'"]:   # E7 > SU3xSU6: 133=(8,1)+(1,35)+2(3,15); 56=2(3,6)+(1,20)
    a=irr[q]; X=mul(a,L2(six)); A=add(ad(a),ad(six),X,X); Y=mul(a,six); V=add(Y,Y,L3(six))
    print('E7 via',q,'+6: dim',A[0],'invariants',ip(A,one),' 56=',dec(V))
sl=lambda d:[n for n in names if irr[n][0]==d]
from itertools import combinations
real=['1','3',"3'",'4','5']
so=lambda d:[c for k in range(1,6) for c in combinations(real,k) if sum(irr[n][0] for n in c)==d]
E={'A1':sl(2),'A2':sl(3),'A3':sl(4),'A4':sl(5),'A6':sl(7),'A7':sl(8),'D5':so(10),'D7':so(14),'E6':[0,0],'E7':[0,0]}
print({k:(len(v),v) for k,v in E.items() if k[0]!='E'})
# E8 Cartan matrix; delete each node, identify Levi type and |omega|^2
edges=[(0,2),(2,3),(1,3),(3,4),(4,5),(5,6),(6,7)]
C=2*eye(8)
for i,j in edges: C[i,j]=C[j,i]=-1
assert C.det()==1
inv=C.inv(); types=['D7','A7','A1 A6','A1 A2 A4','A4 A3','D5 A2','E6 A1','E7']; tot=0
detn={'A':lambda n:n+1,'D':lambda n:4,'E':lambda n:9-n}
for i,t in enumerate(types):
    M=C.copy(); M.row_del(i); M.col_del(i)
    d=1; c=1
    for x in t.split(): d*=detn[x[0]](int(x[1:])); c*=len(E[x])
    assert M.det()==d and inv[i,i]==d
    tot+=c; print(t,'|omega|^2 =',inv[i,i],' elliptic classes',c)
print('TOTAL rank-one',tot)
