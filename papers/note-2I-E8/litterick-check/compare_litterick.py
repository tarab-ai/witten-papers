"""Subject: Lie groups (finite subgroups of E8, representation theory); nothing here concerns cryptography.
Outside check of our classes that factor through A5, against A. J. Litterick, Mem. AMS 1207 (2018), Table 6.254 (Alt5 < E8, characteristic 0):
its Theorem 2 says that the restriction of 248 to any Alt5 in E8 is a line of that table, up to exchanging 3 and 3'.
The table gives feasible characters: a line need not come from a subgroup (Memoir, 3.1.1), and classes with the same character are not separated.
So this can refute a class of ours but cannot prove the list complete. Our side: the maps HM from ../physics/all-rows.
E6, E7: the lines of Tables 6.54, 6.136, 6.137 without fixed vector on the adjoint module, against the components (2,6), (2',6) and (3,6), (3',6)."""
import sys,io,contextlib,pathlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'physics'/'all-rows'))
with contextlib.redirect_stdout(io.StringIO()): from final import HM as R
from collections import Counter
T='''0 14 14 16 20|2 15 15 14 20|3 13 18 13 20|3 14 14 19 17|5 15 15 17 17|6 13 18 16 17|6 14 14 22 14|8 6 6 16 28|8 8 28 8 20|8 15 15 20 14|9 13 18 19 14
10 7 7 14 28|10 19 19 6 20|11 5 10 13 28|11 6 6 19 25|11 8 28 11 17|13 7 7 17 25|13 19 19 9 17|14 5 10 16 25|14 6 6 22 22|14 8 28 14 14|16 0 20 8 28|16 7 7 20 22
16 19 19 12 14|17 5 10 19 22|18 11 11 6 28|19 0 20 11 25|20 10 35 2 17|21 11 11 9 25|22 0 20 14 22|23 10 35 5 14|24 11 11 12 22|28 0 50 0 14|28 2 27 2 25|31 2 27 5 22
35 6 6 43 1|37 7 7 41 1|38 5 10 40 1|43 0 20 35 1|45 11 11 33 1|52 2 27 26 1|78 0 55 0 1'''
T=[tuple(map(int,x.split())) for x in T.replace('\n','|').split('|')]
assert len(T)==42 and all(a+3*b+3*c+4*d+5*e==248 for a,b,c,d,e in T)
key=lambda m:(m[0],min(m[1],m[2]),max(m[1],m[2]),m[3],m[4])
A=[r for r in R if not any(r['m'][5:]) and r['m'][0]<248]; hit=Counter(key(r['m']) for r in A)
print('classes with rho(-1)=1, trivial map left out:',len(A),'  characters up to 3<->3\':',len(hit),'  of these in the table:',sum(k in {key(t) for t in T} for k in hit))
print('classes whose character is missing from the table:',[(r['i'],r['m'][:5]) for r in A if key(r['m']) not in {key(t) for t in T}])
print('table lines without a class of ours:',[t for t in T if key(t) not in hit])
# adjoint modules of E6 and E7 restricted to our components: characters on classes, decomposed over the 9 irreducibles
from dims import F,cl,chars,names
dim=dict(zip(names,(int(str(n)[0]) for n in names))); X=[(k,chars(x)) for k,x in cl]
def dec(f):
    one=f({n:F(dim[n]) for n in names}); o=[]
    for n in names:
        s=one*F(dim[n])
        for k,c in X: s=s+k*(f(c)*c[n])
        assert s.b==0 and s.a%120==0; o.append(int(s.a//120))
    return o
OD=['1','3',"3'",'4','5']
e6=lambda t:lambda c:c[t]*c[t]-F(1)+c['6']*c['6']-F(1)+c[t]*(2*c["4'"]+2*c['6'])                  # (3,1)+(1,35)+(2,20), L^3 6 = 4'+4'+6+6
e7=lambda t:lambda c:c[t]*c[t]-F(1)+c['6']*c['6']-F(1)+2*(c[t]*(F(1)+c['4']+2*c['5']))              # (8,1)+(1,35)+2 x (3,15), L^2 6 = 1+4+5+5
get=lambda v:tuple(v[names.index(n)] for n in OD)
for nm,f,ts,line in(('E6',e6,('2',"2'"),(0,4,5,4,7)),('E7',e7,('3',"3'"),(0,8,9,8,10))):
    got=[get(dec(f(t))) for t in ts]; print(nm,'only line of the Memoir without fixed vector:',line,' ours:',got,'agree' if all(key(g)==key(line) for g in got) else '<<< DIFFERENT')
