from collections import defaultdict,Counter
from fractions import Fraction as Q
from compare import *
from theories import load
def blow(nodes,edges,e):
    """contract all (-1)-curves without using the maps; returns drop of the e8 curve's self-intersection"""
    n={i:c for i,(c,_) in enumerate(nodes)}; E={frozenset(x) for x in edges}; k=0
    while True:
        c=[i for i in n if i!=e and n[i]==1]
        if not c: break
        i=c[0]; nb=[next(iter(x-{i})) for x in E if i in x]
        for j in nb:
            if j==e: k+=1
            else: n[j]-=1
        E={x for x in E if i not in x}
        for a in range(len(nb)):
            for b in range(a): E.add(frozenset((nb[a],nb[b])))
        del n[i]
    return k,len(n)-1
S=lambda n:'SU(%d)'%n
def so(n,l=1):
    return {0:[],1:[],2:[],3:[(S(2),2*l)],4:[(S(2),l)]*2,5:[('Sp(2)',l)],6:[(S(4),l)]}.get(n) if n<7 else [('SO(%d)'%n,l)]
def sp(n,l=1): return [] if n<=0 else [(S(2) if n==1 else 'Sp(%d)'%n,l)]
def su(n,l=1): return [(S(n),l)] if n>1 else []
ES={():[('E8',1)],('su2',):[('E7',1)],('su3',):[('E6',1)],('g2',):[('F4',1)],('f4',):[('G2',1)],('e6',):su(3),('e7',):su(2),
('su2','su2'):so(12),('su2','su3'):su(6),('g2','su2'):sp(3),('so7','su2'):so(5)+su(2),('so8','su2'):None,('so9','su2'):su(2)+su(2,2),('so10','su2'):su(2),
('f4','su2'):su(2,3),('e6','su2'):[],('e7','su2'):[],('su3','su3'):su(3)*2,('g2','su3'):su(3,2),('so7','su3'):su(2,2),('so8','su3'):[],('so9','su3'):[],('so10','su3'):[],('f4','su3'):[],('e6','su3'):[],
('g2','g2'):su(2,8),('g2','so7'):[],('g2','so8'):[],('g2','so9'):[],('f4','g2'):[],('so7',):so(9),('so8',):so(8),('so9',):so(7),('so10',):su(4),('so8','so8'):[],('so7','so8'):[],('so7','so7'):[],('so7','so9'):[],('so11',):so(5),('so12',):so(4),('so11','su2'):su(2)}
def flav(nodes,edges,e):
    nb=defaultdict(list)
    for x,y in edges: nb[x].append(y); nb[y].append(x)
    N=len(nodes); al=lambda i:nodes[i][1]
    par={e:None}; q=[e]
    for x in q:
        for y in nb[x]:
            if y not in par: par[y]=x; q.append(y)
    def lev(i):
        p=set(); x=i
        while x is not None: p.add(x); x=par[x]
        return det(nodes,edges,set(range(N))-p)
    out=[]; done=set()
    k=lambda a:int(a[2:])
    for i,(c,a) in enumerate(nodes):
        if i==e or i in done: continue
        g=[al(j) for j in nb[i] if al(j)]; emp=[j for j in nb[i] if al(j) is None and nodes[j][0]==2]
        add=lambda L:[out.append((t,l*lev(i))) for t,l in L]
        if a is None and c==1:
            if 'e8' in g: continue
            r=ES[tuple(sorted(g))]
            if r is None: out.append(('?so8+su2',lev(i))); continue
            add(r)
        elif a is None and c==2:
            comp=[i]
            for x in comp:
                for y in nb[x]:
                    if al(y) is None and nodes[y][0]==2 and y not in comp: comp.append(y)
            done|=set(comp)
            if any(al(y) in('su2','sp1') for x in comp for y in nb[x]): continue
            out.append((S(2),sum(lev(x) for x in comp)))
        elif a[:2]=='sp':
            n=16+4*k(a)-len(emp)
            for z in g: n-= 8 if z in('so7','so8') else 7 if z=='g2' else k(z) if z[:2]=='so' else 99
            add(so(n))
        elif a=='su2':
            if any(z[:2]=='su' and z!='su2' for z in g) or 'g2' in g or 'so7' in g:
                continue
            comp=[i]
            for x in comp:
                for y in nb[x]:
                    if al(y)=='su2' and y not in comp: comp.append(y)
            done|=set(comp)
            if len(comp)==1:
                add([so(7),[('G2',1)],su(3)][len(emp)]); continue
            F=0
            for x in comp:
                s=sum(al(y)=='su2' for y in nb[x]); o=[y for y in nb[x] if al(y) is None and nodes[y][0]==2]
                other=[al(y) for y in nb[x] if al(y) and al(y)!='su2']
                if s==1 and o: F+=3*lev(x)
                elif s==1 and other: out.append(('??',other)); 
                elif s==1: F+=2*lev(x); out.append((S(2),lev(x)))
                else: F+=2*lev(x)
            out.append((S(2),F))
        elif a[:2]=='su':
            if c==3: continue
            add(su(2*k(a)-sum(k(z) for z in g)-len(emp)))
        elif a=='g2': add(sp(10-3*c-sum(1 for z in g if z in('su2','sp1'))))
        elif a=='f4': add(sp(5-c,3))
        elif a=='e6': add(su(6-c,6))
        elif a=='e7': add({3:[(S(2),24)]}.get(8-c,[]))
        elif a[:2]=='so':
            n=k(a); u=sum(k(z) if z[:2]=='sp' else 1 for z in g if z[:2]=='sp' or z=='su2')
            if n==7: add(sp(3-c)+sp(2*(4-c)-u))
            elif n==8: add(su(2)*(3*(4-c)-u))
            else: add(sp(n-4-c-u)+(sp(4-c,2) if n==9 else []))
    return sorted(out,key=str)
if __name__=='__main__':
    ref=[x for x in HM if x['cent']==[('SU(2)',10.0)]][0]; k0=(178-hom_value(ref))%30
    maps=[(nm(x),(hom_value(x)+k0)%30,sorted([(t,int(l)) for t,l in x['cent']],key=str),x) for x in HM]
    mis=[]; full=[]; prob=[]; used=Counter()
    for i,t in enumerate(load()):
        nd,ed,e=build(t); k,left=blow(nd,ed,e); need=12-(6-k); pr=nd[e][0]
        if left: print('does not contract',i,show(nd,ed,e))
        if need!=pr: mis.append((i,t['page'],tn(t),show(nd,ed,e),'printed',pr,'geometry needs',need)); nd=[list(x) for x in nd]; nd[e][0]=need
        v=int(value(nd,ed,e)[0])%30; f=flav(nd,ed,e)
        c=[j for j,m in enumerate(maps) if m[0]==tn(t) and m[1]==v]
        c2=[j for j in c if maps[j][2]==f]
        if len(c2)>=1: full.append((i,c2))
        else: prob.append((i,t['page'],tn(t),show(nd,ed,e),'dim',v,'levels computed',f,'maps',[maps[j][2] for j in c]))
    print('MISPRINTED LAST CURVE:'); [print('  ',*m) for m in mis]
    print('theories whose dimension AND all levels agree with a map:',len(full),' ambiguous:',[x for x in full if len(x[1])>1])
    hit=Counter(j for _,c in full for j in c[:1]); print('maps hit once:',sum(v==1 for v in hit.values()),'more than once',[ (maps[j][0],maps[j][1]) for j,v in hit.items() if v>1])
    print('NOT AGREEING:'); [print('  ',*p) for p in prob]
