"""Subject: Lie groups (representation theory); nothing here concerns cryptography.
Exact number of E8-classes of homomorphisms SL(2,5)->E8(C), without identifying maps by equal data.
rho <-> (Levi L, L-irreducible rho) up to N_G(L) (Lusztig math/0202111, 1.6; the argument holds for any finite group).
States: (J, labels) for every subset J of the simple roots, labels = the pair of dominant coweights on J.
Moves: J -> J' by w = w_{J+s} w_J (Howlett; Brink-Howlett: these generate all w in W with wJ = J'). Orbits = classes."""
import sys,itertools,pathlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'all-rows'))
from homs import *
from collections import Counter
I=np.eye(8,dtype=int)
def refl(s,v): return v-ip(I[s],v)*I[s]
def w0word(J):
    """longest element of W_J as a word: act on labels <alpha_j,v>, all starting at -1, until dominant"""
    lab={j:-1 for j in J}; word=[]
    while True:
        n=[j for j in J if lab[j]<0]
        if not n: return word
        s=n[0]; a=lab[s]; word.append(s)
        for j in J: lab[j]-=a*int(G[s,j])
def act(word,v):
    for s in word: v=refl(s,v)
    return v
def move(J,s):
    K=tuple(sorted(J+(s,))); w1,w2=w0word(J),w0word(K); img={}
    for j in J:
        v=act(w2,act(w1,I[j])); k=[i for i in range(8) if (v==I[i]).all()]; assert len(k)==1,(J,s,j,v); img[j]=k[0]
    return img
def standard(J,d):
    """state (J, representation on each A or D component): the character of the standard representation (SL_n+1 or SO_2n) is computed from
    the labels, so the answer does not depend on the way rho was written through SL2 x SL2 (needed because of triality on D4)"""
    B=[I[i] for i in J]; out=[]
    for c in comps(B):
        k,p=shape(B,c); lab=[np.array(d[J[x]]) for x in p]; n=len(p)
        if k=='A':
            t=[sum(l*(i+1) for i,l in enumerate(lab))]        # (n+1)*first weight
            for l in lab: t.append(t[-1]-(n+1)*l)
            W=[tuple(int(y)//(n+1) for y in x) for x in t]; assert all((x%(n+1)==0).all() for x in t)
        else:
            wn=(lab[-1]-lab[-2]); assert (wn%2==0).all(); w=[wn//2]; w=[lab[-2]+w[0]]+w
            for l in lab[:-2][::-1]: w=[w[0]+l]+w
            W=[tuple(int(y) for y in x) for x in w]+[tuple(-int(y) for y in x) for x in w]
        out.append((tuple(sorted(J[x] for x in c)),tuple(mult(Counter(W)))))
    return (J,tuple(sorted(out)))
states={}
E_COUNT={6:2,7:2,8:1}                      # Lusztig 1.10, 4.5, 4.6 (E6, E7 also Frey), with the reduction in README
types={}
for rk in range(9):
    for J in itertools.combinations(range(8),rk):
        B=[I[i] for i in J]; cs=comps(B); sh=[shape(B,c)[0] for c in cs]
        types.setdefault('+'.join(sorted(s+str(len(c)) for s,c in zip(sh,cs))) or '0',[]).append(J)
        if 'E' in sh: continue
        for ch in itertools.product(*[choices(B,c) for c in cs]):
            d={}
            for _,x in ch: d.update({J[k]:v for k,v in x.items()})
            states[standard(J,d)]=d
print('Levi types (E8 has 41 classes of parabolic subgroups of W):',len(types))
par={s:s for s in states}
def find(x):
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
jt={J:t for t,l in types.items() for J in l}; pj={J:J for J in jt}
def fj(x):
    while pj[x]!=x: x=pj[x]
    return x
mv={}
for J in jt:
    for s in range(8):
        if s in J: continue
        img=move(J,s); J2=tuple(sorted(img.values())); assert jt[J2]==jt[J]; mv[J,s]=(img,J2); pj[fj(J)]=fj(J2)
print('classes of Levi subgroups:',len({fj(J) for J in jt}))
for (J,l),d in list(states.items()):
    for s in range(8):
        if s in J: continue
        img,J2=mv[J,s]; k=standard(J2,{img[j]:d[j] for j in J}); assert k in states,(J,l,s,k); par[find((J,l))]=find(k)
from collections import Counter
orb=Counter(jt[find(s)[0]] for s in states if find(s)==s)
print('classes with no E-type factor:',sum(orb.values()))
e={}
for t in types:
    n=[int(x[1:]) for x in t.split('+') if x[0]=='E']
    if n:
        rest=[x for x in t.split('+') if x[0]!='E']; assert rest in([],['A1']); e[t]=E_COUNT[n[0]]*(2 if rest else 1)
print('classes with an E-type factor (upper bound from Lusztig):',e)
H=all_homs(); key=lambda x:(tuple(x['m']),x['c'],tuple(x['cent']),x['u1'],x['levi'])
low=Counter(k[4] for k in {key(x) for x in H})
tot={t:orb.get(t,0)+e.get(t,0) for t in types}
print('upper bound = lower bound (different data) for every Levi type:',all(tot[t]==low.get(t,0) for t in types),[ (t,tot[t],low.get(t,0)) for t in types if tot[t]!=low.get(t,0)])
print('TOTAL number of conjugacy classes:',sum(tot.values()))
