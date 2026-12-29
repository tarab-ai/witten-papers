"""Subject: Lie groups (finite subgroups of E6, E7, E8); nothing here concerns cryptography.
Totals against D. D. Frey and A. Ryba, Bull. Inst. Math. Acad. Sin. 13 (2018) 463-480, Table 1: classes of embeddings (classes of subgroups) of Alt5 and SL(2,5)
in the simply connected groups E6, E7, E8. Same method as ../physics/completeness/count.py, for the subdiagrams E6 and E7 of E8.
E-type factors (Lusztig): E6 two, both factoring through Alt5; E7 two, both faithful; E8 one, factoring through Alt5."""
import pathlib
P=pathlib.Path(__file__).resolve().parents[1]/'physics'/'completeness'/'count.py'
HERE=__file__; __file__=str(P); exec(P.read_text().split('states={}')[0]); __file__=HERE
def sub(n): return next(J for J in itertools.combinations(range(8),n) if (lambda B,cs:len(cs)==1 and shape(B,cs[0])[0]=='E')([I[i] for i in J],comps([I[i] for i in J])))
E_COMP={6:[('E6a',0),('E6b',0)],7:[('E7a',1),('E7b',1)],8:[('E8a',0)]}; SWAP={'E6a':'E6b','E6b':'E6a','E7a':'E7b','E7b':'E7a','E8a':'E8a'}
def total(N):
    states={}; par={}
    def key(J,lab):                                    # lab: tuple of (nodes, representation) ; representation = character tuple or name of an E-type component
        return (J,tuple(sorted(lab)))
    data={}
    for rk in range(len(N)+1):
        for J in itertools.combinations(N,rk):
            B=[I[i] for i in J]; cs=comps(B); opts=[]
            for c in cs:
                nodes=tuple(sorted(J[x] for x in c))
                if shape(B,c)[0]=='E': opts.append([(nodes,(nm,),None,f) for nm,f in E_COMP[len(c)]])
                else:
                    o={}
                    for _,x in choices(B,c):
                        d={J[k]:v for k,v in x.items()}; (_,st)=standard(nodes,d); o[st[0][1]]=d
                    opts.append([(nodes,ch,d,None) for ch,d in o.items()])
            for ch in itertools.product(*opts):
                k=key(J,[(a,b) for a,b,_,_ in ch]); states[k]=ch; par[k]=k
    def find(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    mv={}
    for k,ch in states.items():
        J=k[0]
        for s in N:
            if s in J: continue
            if (J,s) not in mv: mv[J,s]=move(J,s)
            img=mv[J,s]; J2=tuple(sorted(img.values())); new=[]
            for nodes,rep,d,_ in ch:
                n2=tuple(sorted(img[x] for x in nodes))
                new.append((n2,rep) if d is None else (n2,standard(n2,{img[j]:d[j] for j in nodes})[1][0][1]))
            par[find(k)]=find(key(J2,new))
    def swap(k):
        o=[]
        for nodes,rep,d,_ in states[k]: o.append((nodes,(SWAP[rep[0]],)) if d is None else (nodes,standard(nodes,{j:(v[1],v[0]) for j,v in d.items()})[1][0][1]))
        return find(key(k[0],o))
    R=[r for r in coef if all(r[i]==0 for i in range(8) if i not in N)]
    def faithful(k):                                   # rho(-1) != 1 in the simply connected group
        J=k[0]; f=False; w=np.zeros(8)
        for nodes,rep,d,e in states[k]:
            if d is None: f=f or bool(e)
            else:
                v=solve([I[i] for i in nodes],[d[i][0]+d[i][1] for i in nodes]); w=w+np.array(v,dtype=float)
        # rho(-1) = exp(pi i w) with w in the coroot lattice; it is 1 iff w/2 is in the coroot lattice
        return f or bool((np.rint(w).astype(int)%2).any())
    cls_=[k for k in states if find(k)==k and k[0]]; out=[]
    for want in(False,True):
        c=[k for k in cls_ if faithful(k)==want]; out.append((len(c),len({frozenset((k,swap(k))) for k in c})))
    return out
PUB={6:((15,10),(32,18)),7:((19,12),(96,51)),8:((31,19),(103,58))}
print('            Alt5: embeddings (subgroups)      SL(2,5): embeddings (subgroups)')
for n in(6,7,8):
    t=total(sub(n) if n<8 else tuple(range(8))); print(f'E{n}  survey 2018  {PUB[n][0]}   {PUB[n][1]}     here  {t[0]}   {t[1]}')
