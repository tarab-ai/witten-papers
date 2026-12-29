"""Generated diagrams against the published list (with and without the corrections of ../all-rows). Then dimension and levels against the 139 maps."""
import sys,pickle,pathlib
from collections import Counter
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'all-rows'))
from levels import *
G=pickle.load(open(sys.argv[1],'rb'))
def tree(nd,ed,e):
    """canonical form; isolated -1 leaves on e8 removed (they are encoded in the last number)"""
    nb=defaultdict(list)
    for x,y in ed: nb[x].append(y); nb[y].append(x)
    def c(r,p): return ('e8' if r==e else (nd[r][0],nd[r][1] or '-'),tuple(sorted((c(x,r) for x in nb[r] if x!=p and not(r==e and nd[x][0]==1 and len(nb[x])==1)),key=repr)))
    return c(e,None)
nmv=lambda a: None if a is None else a[0]+str(a[1])
gen={}; dup=0
for n,ed,al,mode in G:
    nd=[[n[i] if i else 6+n[0],nmv(al[i])] for i in range(len(n))]; ed=[tuple(x) for x in ed]
    t=tree(nd,ed,0); dup+=t in gen; gen[t]=(nd,ed,0,{tuple(k):v for k,v in mode.items() if v})
print('generated',len(G),'as plain diagrams',len(gen),'same diagram with two matter choices',dup)
pub={}
for i,t in enumerate(load()): b=build(t); pub[tree(*b)]=(i,b)
print('published',len(pub))
def s(t,r=None): return repr(t).replace("'",'')
print('in the published list but not generated:'); [print('  ',pub[t][0],show(*pub[t][1])) for t in pub if t not in gen]
print('generated but not in the published list:'); [print('  ',s(t),gen[t][3]) for t in gen if t not in pub]
print('number on the last curve printed differently:',[(pub[t][0],pub[t][1][0][pub[t][1][2]][0],'->',gen[t][0][0][0]) for t in pub if t in gen and pub[t][1][0][pub[t][1][2]][0]!=gen[t][0][0][0]])
ref=[x for x in HM if x['cent']==[('SU(2)',10.0)]][0]; k0=(178-hom_value(ref))%30
maps=[((hom_value(x)+k0)%30,sorted([(t,int(l)) for t,l in x['cent']],key=str)) for x in HM]
hits=[]
for t,(nd,ed,e,m) in gen.items():
    v=int(value(nd,ed,e)[0])%30
    try: fl=flav(nd,ed,e)
    except KeyError as x: fl=['no rule',x]
    h=[j for j,q in enumerate(maps) if q==(v,fl)]; hits.append(h)
    if len(h)!=1: print('  matches',len(h),s(t),v,fl)
print('maps',len(maps),'generated with exactly one map (no row labels used)',sum(len(h)==1 for h in hits),'distinct maps used',len({h[0] for h in hits if h}))
