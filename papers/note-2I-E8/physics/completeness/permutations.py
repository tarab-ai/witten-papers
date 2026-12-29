"""Subject: Lie groups (Weyl group of E8); nothing here concerns cryptography.
For each of the 41 types of Levi subgroups L of E8: which permutations of the isomorphic simple factors does N_G(L) induce, and is the number of classes
from count.py the number of choices 'one component per factor, order of isomorphic factors ignored'?  (This is the proof of Theorem 2 in ../../note.tex.)"""
import io,contextlib,itertools
from math import comb,factorial,prod
from collections import Counter
with contextlib.redirect_stdout(io.StringIO()): import count as K
ELL={'A1':2,'A2':2,'A3':2,'A4':1,'A5':1,'A6':0,'A7':0,'D4':4,'D5':2,'D6':3,'D7':0,'E6':2,'E7':2,'E8':1}
ok=okp=0; total=0
for t,Js in K.types.items():
    facs=Counter(x for x in t.split('+') if x!='0'); J0=Js[0]
    blocks=lambda J:[tuple(sorted(J[x] for x in c)) for c in K.comps([K.I[i] for i in J])]
    # orbit of (ordered tuple of components) under the moves, starting at J0: the end points over J0 are the induced permutations
    start=tuple(sorted(blocks(J0))); seen={(J0,start)}; todo=[(J0,start)]; gens={}
    for J,bl in todo:
        for s in range(8):
            if s in J: continue
            img,J2=K.mv[J,s]; b2=tuple(tuple(sorted(img[x] for x in c)) for c in bl); n=(J2,b2)
            if n not in seen: seen.add(n); todo.append(n)
    perms={b for J,b in seen if J==J0}; full=prod(factorial(m) for m in facs.values()); okp+=len(perms)==full
    n=prod(comb(ELL[f]+m-1,m) for f,m in facs.items()); total+=n; ok+=n==K.tot.get(t,0)
    if any(m>1 for m in facs.values()): print(f'{t:14s} permutations of equal factors induced by N_G(L): {len(perms)} of {full};  choices {prod(ELL[f]**m for f,m in facs.items()):2d} -> classes {n}  (count.py: {K.tot.get(t,0)})')
print('all permutations of isomorphic factors occur:',okp,'of',len(K.types),'types;  product formula = count:',ok,'of',len(K.types),';  sum',total)
