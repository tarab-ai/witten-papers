# E6A1 and A4A2A1 classes: same E8-class on every element of SL(2,5); different index of the centralising A1
from sympy import Matrix, Rational as F, eye, floor
E=[(0,2),(2,3),(1,3),(3,4),(4,5),(5,6),(6,7)]   # Bourbaki, 0-indexed
C=2*eye(8)
for i,j in E: C[i,j]=C[j,i]=-1
ip=lambda a,b:(a.T*C*b)[0]
e=[Matrix(8,1,lambda i,_:int(i==k)) for k in range(8)]
roots={tuple(v) for v in e}; new=list(e)
while new:
    v=new.pop()
    for a in e:
        w=v-ip(v,a)*a
        if tuple(w) not in roots: roots.add(tuple(w)); new.append(w)
assert len(roots)==240
theta=Matrix(max(roots,key=sum)); low6=Matrix(min((r for r in roots if r[6]==r[7]==0),key=sum))
p=[F(0),F(1,2),F(1,3),F(1,4),F(1,5),F(2,5),F(1,6),F(1,10),F(3,10)]; q=[p[i] for i in [0,1,2,3,5,4,6,8,7]]
order=[1,2,3,4,5,5,6,10,10]
def elem(vs,ph):
    G=Matrix(len(vs),len(vs),lambda i,j:ip(vs[i],vs[j])); c=G.LUsolve(Matrix(ph))
    return sum((c[i]*vs[i] for i in range(len(vs))),Matrix([0]*8))
def alcove(x,n):
    while True:
        for a in e:
            t=ip(a,x)
            if t<0: x=x-t*a; break
        else:
            t=ip(theta,x)
            if t<=1: return tuple(n*ip(a,x) for a in e)
            x=x-(t-1)*theta
def E6A1(a,b): return [alcove(elem([low6]+[e[i] for i in (0,2,3,4,5)]+[e[7]],[2*a[k]]+[2*p[k]]*5+[2*b[k]]),order[k]) for k in range(9)]
def A421(t,b): return [alcove(elem([e[i] for i in (4,5,6,7,0,2,1)],[2*p[k]]*4+[2*t[k]]*2+[2*b[k]]),order[k]) for k in range(9)]
pairs=[("(2,2)=(3',2)",E6A1(p,p),A421(q,p)),("(2',2')=(3,2')",E6A1(q,q),A421(p,q)),("(2,2')=(3',2')",E6A1(p,q),A421(q,q)),("(2',2)=(3,2)",E6A1(q,p),A421(p,p))]
for n,a,b in pairs: assert a==b; print('same E8-class on all 9 classes: E6A1 vs A4A2A1',n)
assert len({tuple(a) for _,a,_ in pairs})==4; print('the four pairs have four different fusions')
Ci=C.inv(); print('|omega|^2: E6A1',Ci[6,6],' A4A2A1',Ci[3,3])
