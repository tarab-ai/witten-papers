"""Subject: Lie groups (finite subgroups of E6 and E8, representation theory); nothing here concerns cryptography.
D. D. Frey, J. Algebra 202 (1998) 414-454, Table 1.2: numbers of classes of subgroups Alt5 and SL(2,5) of E6(C) and of embeddings, for each fusion pattern.
Part 1: the same numbers from our method (Levi subgroups of E6, moves w_{J+s} w_J inside W(E6)), pattern by pattern.
Part 2: the class that Lemma 3.9 of the paper leaves out, (2; 5+1) in SL2 x SL6, against (2; 3+3'), element by element, and the two resulting classes in E8.
Patterns are recognised by the character of the 27 and the dimension of the centraliser (Frey's Tables 2.1, 2.5, 3.1, 3.2)."""
import pathlib
P=pathlib.Path(__file__).resolve().parents[1]/'physics'/'completeness'/'count.py'
HERE=__file__; __file__=str(P); exec(P.read_text().split('states={}')[0]); __file__=HERE       # only the definitions of count.py
E6=next(J for J in itertools.combinations(range(8),6) if (lambda B,cs:len(cs)==1 and shape(B,cs[0])[0]=='E')([I[i] for i in J],comps([I[i] for i in J])))
o=[i for i in range(8) if i not in E6]; near=next(i for i in o if any(G[i,j] for j in E6)); far=[i for i in o if i!=near][0]
R27=[r for r in coef if r[near]==1 and r[far]==0]; R72=[r for r in coef if r[near]==0 and r[far]==0]; assert (len(R27),len(R72))==(27,72)
states={}; typ={}
for rk in range(6):
    for J in itertools.combinations(E6,rk):
        B=[I[i] for i in J]; cs=comps(B); sh=[shape(B,c)[0] for c in cs]
        for ch in itertools.product(*[choices(B,c) for c in cs]):
            d={}
            for _,x in ch: d.update({J[k]:v for k,v in x.items()})
            k=standard(J,d); states[k]=d; typ[k]='+'.join(sorted(s+str(len(c)) for s,c in zip(sh,cs))) or '0'
par={s:s for s in states}
def find(x):
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
for (J,l),d in list(states.items()):
    for s in E6:
        if s in J: continue
        img=move(J,s); J2=tuple(sorted(img.values())); assert set(J2)<=set(E6); par[find((J,l))]=find(standard(J2,{img[j]:d[j] for j in J}))
def data(k):
    J,_=k; d=states[k]; B=[I[i] for i in J]
    w=[np.rint(solve(B,[d[i][j] for i in J])).astype(int) if J else np.zeros(8,int) for j in(0,1)]
    f=lambda S,z:tuple(mult(Counter([(ip(r,w[0]),ip(r,w[1])) for r in S]+[(0,0)]*z)))
    return f(R27,0),f(R72,6)
sw=lambda m:(m[0],m[2],m[1],m[3],m[4],m[6],m[5],m[7],m[8]); up=lambda m:min(tuple(m),sw(m))          # order 1 3 3' 4 5 2 2' 4' 6
twin=lambda k:find(standard(k[0],{j:(v[1],v[0]) for j,v in states[k].items()}))
# weights (a,b) of SL2 x SL2 for the characters; tensor products and exterior squares are taken on weights
ten=lambda *x:[(a+c,b+d) for (a,b) in x[0] for (c,d) in x[1]]
lam=lambda w:[(w[i][0]+w[j][0],w[i][1]+w[j][1]) for i in range(len(w)) for j in range(i)]
m27A=lambda two,six:mult(Counter(ten(two,six)+lam(six)))                      # SL2 x SL6: 27 = (2,6)+(1,15)
m27C=lambda a,b,c:mult(Counter(ten(a,b)+ten(b,c)+ten(c,a)))                    # SL3^3 (all representations used are self-dual)
W=lambda *r:wts(list(r)); one2=[(0,0)]*2
# Frey: pattern -> 27-character, dim of centraliser in E6, subgroups, embeddings.  SL(2,5): Tables 3.1, 3.2, 1.2
FR={785:((1,3,0,0,1,2,0,2,0),3,1,2),786:((0,1,1,1,1,1,0,1,1),1,1,2),1368:((1,1,1,2,0,1,2,0,1),4,1,2),3089:((1,2,0,1,0,2,1,1,1),2,1,2),3141:((1,1,1,1,0,1,1,0,2),1,1,1),
800:((1,3,0,0,1,0,0,0,2),3,1,2),1556:((1,0,0,1,2,0,0,0,2),3,1,1),3088:((2,0,3,0,0,0,4,2,0),4,1,2),1504:((2,0,1,0,2,0,2,2,0),4,1,2),3105:((2,2,1,0,0,0,2,0,2),2,1,2),
1419:((3,0,4,0,0,0,4,1,0),9,1,2),1401:((3,4,0,0,0,0,3,0,1),9,1,2),934:((4,0,1,2,0,2,4,0,0),7,1,2),951:((6,0,3,0,0,0,6,0,0),11,1,2),4438:((6,0,0,0,1,0,0,4,0),11,1,1),
3868:((7,0,0,1,0,4,4,0,0),16,1,1),3847:((8,0,1,0,0,0,8,0,0),22,1,2),2294:((15,0,0,0,0,0,6,0,0),35,1,2)}
for p,(m,*_) in FR.items(): assert sum(x*y for x,y in zip(m,(1,3,3,4,5,2,2,4,6)))==27,p
# Alt5: Tables 2.1, 2.5 (embedding in SL6 or SL3^3), 1.2; 361 and 694 have only an SO(10)-embedding and are recognised by the remaining rows of dimension 1 and 8
FR.update({272:(m27C(W('3'),W('3'),W("3'")),0,1,2),302:(m27C(W('3'),W('3'),W('3')),2,1,2),557:(m27A(one2,W('5','1')),4,1,1),753:(m27A(one2,W('4','1','1')),7,2,2),
769:(m27A(one2,W('3','1','1','1')),16,1,2),1312:(m27A(one2,W('3','3')),14,1,2),1341:(m27A(one2,W('3',"3'")),8,1,1),361:(None,1,1,1),694:(None,8,1,2)})
T={(up(m),c):p for p,(m,c,_,_) in FR.items() if m}
got={}
for k in states:
    if find(k)==k and k[0]: m,a=data(k); got.setdefault((up(m),a[0]),[]).append(k)
print('Part 1. Order of characters: 1 3 3\' 4 5 2 2\' 4\' 6'); agree=0; seen=set(); te=0
for (m,c),ks in sorted(got.items(),key=lambda z:(any(z[0][0][5:]),z[0][1])):
    p=T.get((m,c)) or {1:361,8:694}[c]; assert p not in seen; seen.add(p)
    n=(len({frozenset((k,twin(k))) for k in ks}),len(ks)); te+=n[1]; ok=n==FR[p][2:]; agree+=ok
    print(f'{p:5d} centraliser dim {c:2d}  Frey (subgroups, embeddings) {FR[p][2:]}  here {n}  Levi types',sorted({typ[k] for k in ks}),'' if ok else ' <<< DIFFERENT')
p,=set(FR)-seen; assert p==272 and m27C(W('3'),W('3'),W("3'"))==m27A(W("2'"),W('6')); te+=2; agree+=FR[272][2:]==(1,2)
print('  272 centraliser dim  0  is the class of type E6, (2,6) in SL2 x SL6: here (1, 2), from Lusztig')
print('patterns that agree:',agree,'of',len(FR),';  embeddings in E6: here',te,', Frey',sum(x[3] for x in FR.values()))
print("Part 2. SL2 x SL6 modulo (-1,-1) in E6: (2; 5+1) against (2; 3+3')")
ang={'4':(1,4),'3':(1,3),'6':(1,6),'5':(1,5),'10':(1,10)}
def eig(rep,g):
    """exponents mod 60 of the eigenvalues of an element of order g; 2 has angle 60/g, 2' three times that for orders 5, 10 (and +-1 times it otherwise)"""
    t=60//g; u=3*t if g in(5,10) else t
    return sorted((a*t+b*u)%60 for a,b in wts(rep))
for g in(4,3,6,5,10):
    a,b,x=eig(['5','1'],g),eig(['3',"3'"],g),eig(['2'],g); neg=lambda v:sorted((e+30)%60 for e in v)
    print(f'  order {g:2d}: 5+1 {a}  3+3\' {b}  ','conjugate in SL2 x SL6' if a==b else 'conjugate after multiplying by (-1,-1)' if a==neg(b) and x==neg(x) else '<<< NOT CONJUGATE')
def m248(x,two,six):
    v=ten(two,six)+lam(six); e6=[(p-r,q-s) for p,q in two for r,s in two]+[(p-r,q-s) for p,q in six for r,s in six]
    c=Counter(e6); c[(0,0)]-=2; c.update(ten(two,[(p+r+z,q+s+t) for i,(p,q) in enumerate(six) for j,(r,s) in enumerate(six) if j<i for k,(z,t) in enumerate(six) if k<j]))
    a2=Counter((p-r,q-s) for p,q in x for r,s in x); a2[(0,0)]-=1; c.update(a2); c.update(ten(x,v)); c.update(ten(x,v)); assert sum(c.values())==248; return mult(c)
print('  E8, SL3 x E6: restriction of 248 (his Table 7.2: 769 with 786 gives 188/174)')
for x in('3',"3'"):
    a,b=m248(W(x),W('2'),W('5','1')),m248(W(x),W('2'),W('3',"3'")); print(f'   ({x}; 2; 5+1)',a,f"   ({x}; 2; 3+3')",b,'equal' if a==b else '<<< DIFFERENT','  pattern',{(3,6,6,8,13,4,4,6,12):174,(3,5,7,8,13,4,6,8,10):188}.get(up(a)) or {up((3,6,6,8,13,4,4,6,12)):174,up((3,5,7,8,13,4,6,8,10)):188}[up(a)])
