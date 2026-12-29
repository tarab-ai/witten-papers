"""Subject: Lie groups and 6d quantum field theories (mathematical physics); nothing here concerns cryptography.
Writes table139.tex, the appendix of note.tex: every homomorphism SL(2,5)->E8 with its 6d theory. Data: physics/all-rows (final.py). Runs about two minutes."""
import sys,io,contextlib,pathlib,re
from collections import Counter,defaultdict
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent/'physics/all-rows'))
with contextlib.redirect_stdout(io.StringIO()): from final import *
A=lambda a: re.sub(r'([a-z]+)(\d+)',r'\\mathfrak{\1}_{\2}',a.replace('sp1','sp1'))
cv=lambda c,a: f'\\overset{{{A(a)}}}{{{c}}}' if a else str(c)
def diagram(nd,ed,e,last,printed):
    main=[cv(c,a) for c,a in nd[:e]]; s='\\,'.join(main+[f'({last})'+('^{\\dagger}' if last!=printed else '')])
    nb=defaultdict(list)
    for x,y in ed:
        if max(x,y)>e: nb[x].append(y); nb[y].append(x)
    br=[]
    for r in range(e+1):
        for y in nb[r]:
            p=[y]; q=r
            while True:
                z=[w for w in nb[p[-1]] if w!=q]
                if not z: break
                assert len(z)==1; q=p[-1]; p.append(z[0])
            br.append((r,'\\,'.join(cv(*nd[i]) for i in p[::-1])))
    out='$'+s+'$'
    for (r,t),n in Counter(br).items():
        al=nd[r][1]; assert r==e or sum(a==al for _,a in nd[:e])==1
        out+=f'; {"twice " if n==2 else ""}${t}$ on $\\mathfrak e_{{{al[1:]}}}$' if al[0]=='e' else f'; ${t}$ on $\\mathfrak f_4$'
    return out
E7={"so3'+4+5+2":'(3,6)',"so3+4+5+2'":"(3',6)"}
def comp(l):
    l=re.sub(r'(\d)(?=\')',r'\1',l)
    if l in E7: return E7[l]                       # A1D6 label -> the same class in A2A5 (c mod 120 agrees: 39 and 111; checked below)
    if l in("2+6","2'+6"): return '('+l.replace('+',',')+')'
    return l[2:] if l.startswith('so') else l
size=lambda l:1e3 if '(' in l else sum(int(y) for y in re.findall(r'\d',l))
def grp(cent,u1):
    f=lambda t: re.sub(r'S([UOp])\((\d+)\)',lambda m:{'U':'SU','O':'SO','p':'Sp'}[m[1]]+'('+m[2]+')',t) if '(' in t else t[0]+'_'+t[1]
    s='\\times '.join(f"{f(t)}{'['+str(int(l))+']' if l!=1 else ''}" for t,l in cent)+('\\times ' if cent and u1 else '')+({0:'',1:'U(1)',2:'U(1)^2'}[u1])
    return '$'+(s or '1')+'$'
rows=[]
for i,((r,b),h_) in enumerate(zip(L,H)):
    x=HM[h_[0]]; assert len(h_)==1; nd,ed,e=b; k,_=blow(*b)
    if x['levi']=='E7': assert int(x['c'])=={'(3,6)':39,"(3',6)":111}[comp(x['rep'][0])]
    lv='-' if x['levi']=='0' else ''.join(f'{t}_{n}'+(f'^{{{m}}}' if m>1 else '') for (t,n),m in sorted(Counter((y[0],y[1:]) for y in x['levi'].split('+')).items(),key=lambda z:(-int(z[0][1]),z[0][0])))
    reps=sorted((comp(l) for l in x['rep']),key=lambda l:(-size(l),l)); d=int((hom_value(x)+128)%30)
    assert d==int(value([[c if j!=e else 6+k,a] for j,(c,a) in enumerate(nd)],ed,e)[0])%30
    n={137:'A',138:'B'}.get(i,str(i))+('$^{*}$' if i==19 else '')
    rows.append((i,f"{n} & {grp(x['cent'],x['u1'])} & ${lv}$ & ${'$; $'.join(reps) or '-'}$ & {int(x['c'])} & {d} & {diagram(nd,ed,e,6+k,nd[e][0])}\\\\"))
order=lambda i:{19:5.1,137:19.5,138:25.5}.get(i,i)
out=[]; last=None
for _,l in sorted(rows,key=lambda z:order(z[0])):
    C=re.sub(r'\[\d+\]','',l.split(' & ')[1])                       # a thin rule whenever the type of the centraliser changes
    if last is not None and C!=last: out.append('\\sep')
    out.append(l); last=C
open('table139.tex','w').write('\n'.join(out)+'\n'); print(len(rows))
