import re,pickle
from parse import items
ALG={'su','so','sp','e','f','g'}
def load():
    # section B.5: from page 60 heading to References
    start=[(i[0],i[1]) for i in items if i[4]=='B.5' and i[0]==60][0]; end=[(i[0],i[1]) for i in items if i[4]=='References'][0]
    it=[i for i in items if start<(i[0],i[1])<end]
    bases=[i for i in it if i[4].startswith('...[E') ]
    heads=[]
    ys=sorted({(i[0],round(i[1],0)) for i in it})
    for p,y in ys:
        row=sorted([i for i in it if i[0]==p and abs(i[1]-y)<1.2 and i[5]>9],key=lambda i:i[2]); t=''.join(i[4] for i in row)
        if row and row[0][2]<150 and ':' in t:
            # superscripts/subscripts such as 6 in E6
            small=[i for i in it if i[0]==p and abs(i[1]-y)<8 and i[2]<row[-1][3]+10 and i not in row]
            heads.append((p,y,t,' '.join(i[4] for i in sorted(small,key=lambda i:i[2]))))
    bl=sorted((b[0],b[1]) for b in bases); out=[]
    for n,(p,y) in enumerate(bl):
        row=[i for i in it if i[0]==p and abs(i[1]-y)<1 ]
        cur=sorted([((i[2]+i[3])/2,int(re.sub(r'\D','',re.sub(r'\].*?(\d)$',r'\1',i[4])))) for i in row if re.fullmatch(r'(.*\])?\(?\d+\)?',i[4]) and not i[4].startswith('(') or re.fullmatch(r'\(\d\d?\)',i[4]) and i is max([j for j in row if re.fullmatch(r'\(\d\d?\)',j[4])],key=lambda j:j[2])])
        prev=[q for q in bl if q<(p,y) and q[0]==p]; nxt=[q for q in bl if q>(p,y) and q[0]==p]
        hd=[h for h in heads if (h[0],h[1])<(p,y)][-1]
        top=max([prev[-1][1]+12 if prev else 0]+([hd[1]+8] if hd[0]==p else [])); 
        hn=[h[1] for h in heads if h[0]==p and h[1]>y]
        bot=min([nxt[0][1]-1 if nxt else 740]+[x-6 for x in hn])
        loc=[i for i in it if i[0]==p and top-6<i[1]<bot and abs(i[1]-y)>=1]
        # stacked curves: full-size digits off the base row
        st=[((i[2]+i[3])/2,i[1],int(i[4])) for i in loc if re.fullmatch(r'\d',i[4]) and i[5]>9]
        algs=[]
        for i in loc:
            m=re.fullmatch(r'(su|so|sp|e|f|g)',i[4])
            if m and i[5]<10 or (m and i[1]<y):
                c=[j for j in loc if re.fullmatch(r'\d+',j[4]) and j[5]<9 and -2<j[2]-i[3]<4 and 0<j[1]-i[1]<5]
                if c: algs.append(((i[2]+c[0][3])/2,i[1],i[4]+c[0][4]))
        fl=[((i[2]+i[3])/2,i[1],i[4]) for i in row+loc if '[' in i[4] or 'U@' in i[4]]
        out.append(dict(page=p,y=y,head=hd[2]+' | '+hd[3],cur=cur,st=st,algs=algs,fl=fl))
    return out
if __name__=='__main__':
    T=load(); print(len(T))
    for k,t in enumerate(T):
        lab={}
        for x,yy,a in t['algs']:
            c=min(range(len(t['cur'])),key=lambda j:abs(t['cur'][j][0]-x)); d=abs(t['cur'][c][0]-x)
            lab.setdefault(c,[]).append((a,round(d),round(t['y']-yy)))
        s=' '.join(f"{c}"+(':'+'/'.join(f'{a}' if d<7 and 8<=h<=16 else f'{a}?{d},{h}' for a,d,h in lab[j]) if j in lab else '') for j,(x,c) in enumerate(t['cur']))
        print(k,t['page'],round(t['y']),t['head'],'|',s,'| stack',[(c,round(x-t['cur'][min(range(len(t['cur'])),key=lambda j:abs(t['cur'][j][0]-x))][0]),min(range(len(t['cur'])),key=lambda j:abs(t['cur'][j][0]-x)),round(t['y']-yy)) for x,yy,c in t['st']])
