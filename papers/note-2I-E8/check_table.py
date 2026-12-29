"""Subject: Lie groups (representation theory); nothing here concerns cryptography.
Reads only the printed appendix table139.tex and recomputes, for every row, the class c mod 120 by the rule in the note and the rank of C from [L,L]."""
import re
from collections import Counter
ix={'1':0,'2':1,"2'":49,'3':4,"3'":196,'4':100,"4'":10,'5':20,'6':35}
rk=lambda C:0 if C=='1' else sum(2 if x=='U(1)^2' else 1 if x=='U(1)' else (lambda t,n:n-1 if t=='SU' else n//2 if t=='SO' else n)(*(lambda m:(m[1],int(m[2])))(re.match(r'(SU|SO|Sp)\((\d+)\)',x))) if x[0] in 'SU' else int(re.match(r'[A-Z]_(\d)',x)[1]) for x in C.split('\\times '))
good=0; rows=[l for l in open('table139.tex') if '&' in l]
for l in rows:
    no,C,LL,comp,c,d,_=[x.strip().strip('$') for x in l.split(' & ')]
    fac=[(t,int(n)) for t,n,m in re.findall(r'([ADE])_(\d)(?:\^\{(\d)\})?',LL) for _ in range(int(m or 1))]; rep=[] if comp=='-' else [x.strip('$ ') for x in comp.split(';')]
    tot=0; left=list(fac)
    for r in rep:
        if '(' in r: tot+=sum(ix[x] for x in r.strip('()').split(',')); f=('E',7 if '3' in r else 6)
        else:
            p=r.split('+'); s=sum(ix[x] for x in p); dim=sum(int(x[0]) for x in p)
            D=[f for f in left if f[0]=='D' and 2*f[1]==dim]; A=[f for f in left if f==('A',dim-1)]
            if len(p)>1 or (D and not A): f=D[0] if D else ('E',8); assert s%2==0; tot+=s//2
            else: f=A[0]; tot+=s
        left.remove(f)
    ok=not left and tot%120==int(c) and rk(C)==8-sum(n for _,n in fac); good+=ok
    if not ok: print('CHECK',no,C,LL,comp,c,tot%120,rk(C),left)
print('rows',len(rows),' c and rank of C reproduced:',good)
