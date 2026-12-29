"""Corrected table: 137 published diagrams (5 misprints fixed by contraction, 1 moved to the SU(2) row) + 2 new ones, against the 139 maps."""
from levels import *
ref=[x for x in HM if x['cent']==[('SU(2)',10.0)]][0]; k0=(178-hom_value(ref))%30
maps=[(nm(x),(hom_value(x)+k0)%30,sorted([(t,int(l)) for t,l in x['cent']],key=str)) for x in HM]
def chain(l): return [list(x) for x in l],[(i,i+1) for i in range(len(l)-1)],len(l)-1
E=(12,'e8'); tail=[(3,'g2'),(2,'su2'),(2,None),(1,None),E]
def test(row,nd,ed,e):
    k,left=blow(nd,ed,e); assert left==0; nd=[list(x) for x in nd]; nd[e][0]=6+k
    v=int(value(nd,ed,e)[0])%30; f=flav(nd,ed,e); return [j for j,m in enumerate(maps) if (row is None or m[0]==row) and m[1]==v and m[2]==f],v,f
L=[(tn(t),build(t)) for t in load()]
L=[('SU(2)' if (r=='SU(2)×U(1)' and show(*b).startswith('2 2:su2 2:su2 2:su2 2 1')) else r,b) for r,b in L]
L+=[('SU(2)',chain([(2,'su2'),(3,'g2'),(1,None)]+tail)),('SU(2)×U(1)',chain([(2,'su2'),(3,'so7'),(1,None)]+tail))]
H=[test(r,*b)[0] for r,b in L]
print('maps',len(maps),'theories',len(L),'each theory has exactly one map:',all(len(h)==1 for h in H),'each map used once:',sorted(h[0] for h in H if h)==list(range(len(maps))))
print('distinct levels occurring:',dict(sorted(Counter(l for m in maps for _,l in m[2]).items())))
print('CONTROL 1: published label SU(2)xU(1) kept for su2^3 ->',test('SU(2)×U(1)',*chain([(2,None),(2,'su2'),(2,'su2'),(2,'su2'),(2,None),(1,None),E])))
# control 2: change one gauge algebra by one step in every diagram; how often does the result still fit some map of its own row?
up={'su2':'su3','su3':'g2','g2':'so7','so7':'so8','so8':'so9','so9':'so10','so10':'so11','f4':'e6','e6':'e7'}
n=fit=0
for r,(nd,ed,e) in L:
    for i,(c,a) in enumerate(nd):
        if a in up and i!=e:
            m=[list(x) for x in nd]; m[i][1]=up[a]
            try: t=test(r,m,ed,e)
            except (KeyError,ValueError,AssertionError,TypeError): continue
            n+=1; fit+=len(t[0])>0
print('CONTROL 2: altered diagrams tested',n,'still fitting a map of the same row',fit)
# control 3: other sign choices / constants
for s1 in (1,-1):
    for s2 in (1,-1):
        best=0
        for c in range(0,120):
            cnt=0
            vals=Counter((nm(x),(s1*h(x['m'])+s2*Q(x['c'],4)+Q(c,4))%30) for x in HM)
            for (r,b) in L:
                k,_=blow(*b); nd=[list(x) for x in b[0]]; nd[b[2]][0]=6+k; key=(r,Q(int(value(nd,b[1],b[2])[0])%30))
                if vals[key]>0: vals[key]-=1; cnt+=1
            best=max(best,cnt)
        print('CONTROL 3: signs',s1,s2,'best over all constants: dimensions matched',best,'of',len(L))
