"""Write the explicit models (rays, monomial exponents and integer coefficients of f and g) to models.json."""
import json
from build import *
from run import chain, CASES
out={}
for name,s in CASES:
    n,a=chain(s); r=realise(n,a)
    if not r[0]: continue
    # rebuild the realised model (same choice, first seed that works)
    lof=[0]+[c[0] for c in r[1]]+[0]; log=[0]+[c[1] for c in r[1]]+[0]
    for sd in range(4):
        M=Model(n,lof,log,seed=sd); rng=random.Random(sd)
        T=[i+1 for i,x in enumerate(a) if x in('so7','so8')]; okt=True
        for rnd in range(6):
            for i in (T if rnd%2==0 else T[::-1]): okt=okt and tune(M,i,a[i-1],rng)
            if not okt or all(kodaira(M,i)[0][1:]==(a[i-1],) for i in T if isinstance(kodaira(M,i)[0],tuple)): break
        if okt and report(M,a,leaves=12-n[-1])[0]: break
    out[s]=dict(name=name.strip(),curves=n,algebras=a,rays=M.v,f=[[m[0],m[1],c] for m,c in M.f.items() if c],g=[[m[0],m[1],c] for m,c in M.g.items() if c])
json.dump(out,open('models.json','w'))
print({k:(len(v['f']),len(v['g'])) for k,v in out.items()})
