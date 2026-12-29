# Higgs-branch dimension (mod 30) of the theory attached to each of the 16 homomorphisms, against the 14 published quivers.
# homomorphism: dim = const + eps*h(rho) + s*30*c(rho)/120 (mod 30), h = (1/240) sum_{g!=1} (chi_248(g)-248)/(2-chi_2(g)), c = instanton class in Z/120
from fractions import Fraction as Q
import itertools
# Q(sqrt5): (a,b)=a+b*phi, phi^2=phi+1
class F:
    def __init__(s,a,b=0): s.a,s.b=Q(a),Q(b)
    def __add__(s,o): o=o if isinstance(o,F) else F(o); return F(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return F(-s.a,-s.b)
    def __sub__(s,o): return s+(-(o if isinstance(o,F) else F(o)))
    def __mul__(s,o):
        o=o if isinstance(o,F) else F(o); return F(s.a*o.a+s.b*o.b,s.a*o.b+s.b*o.a+s.b*o.b)
    __rmul__=__mul__
    def inv(s): n=s.a*s.a+s.a*s.b-s.b*s.b; return F((s.a+s.b)/n,-s.b/n)
ph=F(0,1); cj=lambda x:F(x.a+x.b,-x.b)
# classes: size, chi_2, chi_2'   (orders 2,4,3,6,5a,5b,10a,10b); order 10: 2cos36=phi, 2cos108=1-phi
cl=[(1,F(-2)),(30,F(0)),(20,F(-1)),(20,F(1)),(12,ph-1),(12,-ph),(12,ph),(12,1+(-ph))]
def sym(x,n):
    a,b=F(1),x
    for _ in range(n-1): a,b=b,x*b-a
    return b
def chars(x):
    y=cj(x); 
    return dict(zip(['1','3',"3'",'4','5','2',"2'","4'",'6'],[F(1),sym(x,2),sym(y,2),x*y,sym(x,4),x,y,sym(x,3),sym(x,5)]))
names=['1','3',"3'",'4','5','2',"2'","4'",'6']
sw=lambda m:[m[0],m[2],m[1],m[3],m[4],m[6],m[5],m[7],m[8]]
# (index, name, multiplicities in 248, c)
H=[]
def add(i,n,m,c,tw=True):
    H.append((i,n,m,c%120))
    if tw: H.append((i,n+' ~',sw(m),49*c%120))
c={'2':1,"2'":49,'3':4,"3'":196,'4':100,"4'":10,'5':20,'6':35}
E=lambda s:[int(x) for x in s.replace(';',',').split(',')]
add(1,'E7 (3,6)',E('3,9,8,8,10;0,4,8,12'),c['3']+35)
add(3,'E6A1 (2,6);2',E('3,6,6,8,13;4,4,6,12'),36+1)
add(3,"E6A1 (2,6);2'",E('3,5,7,8,13;4,6,8,10'),36+49)
add(15,"A4A2A1 5;3';2",E('3,6,6,8,13;4,4,6,12'),20+196+1)
add(15,"A4A2A1 5;3';2'",E('3,5,7,8,13;4,6,8,10'),20+196+49)
add(6,"D5A2 3+3'+4;3",E('3,8,5,7,10;4,6,6,14'),150+4)
add(24,'D5A2 1+4+5;3',E('3,18,13,13,20;0,0,0,0'),60+4)
add(10,"A4A3 5;4'",E('3,6,6,9,9;4,4,10,12'),30,False)
add(40,'A4A3 5;4',E('3,14,14,19,17;0,0,0,0'),120,False)
def h(m):
    t=F(0)
    for k,x in cl:
        d=chars(x); chi=sum((mm*d[n] for mm,n in zip(m,names)),F(0)); t=t+k*(chi-248)*(F(2)-x).inv()
    assert t.b==0,t.b
    return t.a/240
# theories: (level, name, nT, nH-nV) left of the first e8 curve, extra E-strings included
su2,su3,g2,so8,f4,e7=3,8,14,28,52,133
R=8-g2-su2         # g2 su2 on 3 2 ( 2 1 )
Tq=[(3,'2(su2 su3 su2)2 1',6, 18+2+2-(3+8+3)),
(15,'222221',6,5),(15,'2(su2 su2)2 1 +1',6,4+6+2-6),(10,'22221 +1',6,4),(6,'2221 +2',6,3),(3,'221 +3',6,2),(1,'21 +4',6,1),
(1,'g2 so8',8,7-g2-so8+R),(6,'su3 f4',8,26-su3-f4+R),(3,'so8 g2 f4',10,7-so8-g2-f4+R),(3,'f4 su3 f4',10,26-f4-su3-f4+R),
(15,'g2su2 f4',9,R-f4+R),(15,'f4 1 su2g2 f4',11,-f4+R-f4+R),(24,'e7 1 su2g2 f4',11,84-e7+R-f4+R)]
# proposed for the two unmatched homomorphisms
NEW=[(24,'2(su2 su2 su2)2 1 [listed as SU(2)xU(1)]',6,8+4+4-9),(40,'(su2 g2)1(g2 su2)2 1 [not listed]',7,R+R)]
if __name__=='__main__':
    Tq=Tq+NEW
    for eps,s in itertools.product((1,-1),(1,-1)):
        hv=[(i,n,(eps*h(m)+s*Q(c,4))%30) for i,n,m,c in H]
        tv=[(l,n,Q(29*t+x)) for l,n,t,x in Tq]
        for (i,n,v) in hv:
            if i==10: k0=(next(d for l,_,d in tv if l==10)-v)%30
        ok=sum(any(i==l and (v+k0-d)%30==0 for i,_,v in hv) for l,_,d in tv)
        print('signs',eps,s,'theories matched',ok,'of 16')
        if ok>=12:
            for i,n,v in sorted(hv): print(f'  index {i:2d} {n:18s} dim mod 30 = {(v+k0)%30}   theories:',[(q,int(d)) for l,q,d in tv if l==i and (v+k0-d)%30==0])
