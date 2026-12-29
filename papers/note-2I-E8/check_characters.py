# 248|2I and centraliser dimension for the 16 rank-one classes, from factor data only
import itertools
exec(open('check_counts.py').read().split("print('L2(6)=")[0])
def alt(f,k): # exterior power via Newton with power maps
    pw=lambda i,n: [j for j,(m,u) in enumerate(cl) if abs(N(u)-2*cos(n*acos(N(cl[i][1])/2)).evalf())<1e-9][0]
    out=[]
    for i in range(9):
        p=[None]+[f[pw(i,n)] for n in range(1,k+1)]; e=[Integer(1)]
        for m in range(1,k+1): e.append(expand(sum((-1)**(j-1)*e[m-j]*p[j] for j in range(1,m+1))/m))
        out.append(e[k])
    return R(out)
def key(f): return tuple(int(ip(f,irr[n])) for n in names)
ad=lambda f:add(mul(f,f),neg(one))
m=mul; res=[]
def rec(t,l,f): 
    assert f[0]==248,(t,f[0]); k=key(f); res.append((t,l,k)); print(t,l,'dim C =',k[0],dict(zip(names,k)))
two=lambda x:add(x,x)
# E6xA1 and E7 inside E8 through 248 decompositions, U(1) centre invisible to 2I
def e6(q): a=irr[q]; return add(ad(a),ad(six),m(a,alt(six,3))), add(m(a,six),alt(six,2))
def e7(q): a=irr[q]; X=m(a,alt(six,2)); return add(ad(a),ad(six),X,X), add(two(m(a,six)),alt(six,3))
for q in ['3',"3'"]: # 248 = 133+3*1+2*56
    A,V=e7(q); rec('E7',q,add(A,one,one,one,two(V)))
for q in ['2',"2'"]:
  for p in ['2',"2'"]: # E6xSU3: (78,1)+(1,8)+2(27,3), 3 -> p+1
    A,V=e6(q); b=add(irr[p],one); rec('E6A1',(q,p),add(A,ad(b),two(m(V,b))))
for a in ['2',"2'"]:
  for b in ['3',"3'"]: # A4xA4: (24,1)+(1,24)+2(10,5)+2(5,10); second 5 -> a+b
    c=add(irr[a],irr[b]); f=irr['5']; rec('A4A2A1',(a,b),add(ad(f),ad(c),two(m(alt(f,2),c)),two(m(f,alt(c,2)))))
for d in ['4',"4'"]: # second A4: 5 -> 4 + 1
    c=add(irr[d],one); f=irr['5']; rec('A4A3',d,add(ad(f),ad(c),two(m(alt(f,2),c)),two(m(f,alt(c,2)))))
# D5xA3: 248=(45,1)+(1,15)+(10,6)+2(16,4); spinors from Spin4xSpin6 (4=2x2')
sp={'1+4+5':(add(one,irr['4'],irr['5']),"4'"),"3+3'+4":(add(irr['3'],irr["3'"],irr['4']),'4')}
for d,(v,w) in sp.items():
  chk=add(alt(irr[w],2),irr['4']); assert all(simplify(x-y)==0 for x,y in zip(chk,v))
  s16=m(add(irr['2'],irr["2'"]),irr[w])
  for b in ['3',"3'"]:
    c=add(irr[b],one); rec('D5A2',(d,b),add(alt(v,2),ad(c),m(v,alt(c,2)),two(m(s16,c))))
print('distinct 248 characters:',len({r[2] for r in res}),'of',len(res))
for x,y in itertools.combinations(res,2):
    if x[2]==y[2]: print('SAME CHARACTER:',x[:2],y[:2])
