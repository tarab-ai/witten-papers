# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles. It has nothing to do with cryptography, code-breaking or security.
# Complete list of the summands of Rh_* on B-0 from the integral lattice Gamma at every stratum, and ALL Betti numbers of
# M and M-X_0 from it: genus 2, 5 points, 6 points. (genus2.md 1.1-1.5)
# Y = hyperelliptic curve over the free zeros of q and the fixed points; H = H_1(Y,Z), chain e_1,e_2,.. , <e_i,e_{i+1}> = 1.
#   n points: Gamma = H.   genus 2: Gamma = {v = tr(a)/2 : a in A}, A = 2H+Z.c12, form <v,v'> = <a,a'>/2, c12 = arc x1-x2.
import itertools, sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from math import comb
def chain(r): return sp.Matrix(r,r,lambda i,j:1 if j==i+1 else -1 if i==j+1 else 0)
def E(r,*k): return sp.Matrix(r,1,lambda i,j:1 if i+1 in k else 0)
def snf(M):
    D=smith_normal_form(M,domain=sp.ZZ); return sorted(abs(D[i,i]) for i in range(min(D.shape)))
def lam(M,k):
    n=M.shape[0]; S=list(itertools.combinations(range(n),k))
    return sp.Matrix(len(S),len(S),lambda i,j:M.extract(list(S[i]),list(S[j])).det() if k else 1)
def inv(ms,k):   # dim of invariants on Lambda^k
    n=ms[0].shape[0]; return comb(n,k)-sp.Matrix.vstack(*[lam(m,k)-sp.eye(comb(n,k)) for m in ms]).rank()
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def padd(a,b,s=1):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(n)]
tor=lambda r:[comb(r,k) for k in range(r+1)]
class Space:
    def __init__(s,name,r,genus2):
        s.name,s.r,s.g2=name,r,genus2; s.J=chain(r)
    # local data in H: arcs c_Y; twist on H: line T^2, collision of the free zeros T
    def lattice(s,c12):
        if not s.g2: return sp.eye(s.r),1
        gens=sp.Matrix.hstack(2*sp.eye(s.r),c12)          # columns span A; basis by completing c12 (primitive)
        i=next(i for i in range(s.r) if abs(c12[i])==1)
        B=2*sp.eye(s.r); B[:,i]=c12; return B,sp.Rational(1,2)
    def stratum(s,c12,cyc):   # cyc = list of (kind, arc in H), kind 'D' (free zero meets a fixed point) or 'Q'
        B,f=s.lattice(c12); form=f*B.T*s.J*B; out=[]
        for kind,cY in cyc:
            if s.g2: c,m=(2*cY,1) if kind=='D' else (cY,2)
            else:    c,m=(cY,2) if kind=='D' else (cY,1)
            cB=B.inv()*c; assert all(x.is_integer for x in cB); out.append((cB,m))
        return form,out
def fibre(form,cyc):          # orthogonal cycles: cover of prod I_m times torus, component data
    r=len(cyc); n=form.shape[0]
    phi=sp.Matrix.vstack(*[(form*c).T for c,m in cyc])     # v -> <v,c_k>
    d=snf(phi); order=sp.prod(d)
    chars=[]                                               # characters of Z^r/phi(Gamma) (here of order <= 2)
    for eps in itertools.product((0,1),repeat=r):
        if all(sum(eps[k]*phi[k,j] for k in range(r))%2==0 for j in range(n)): chars.append(eps)
    assert len(chars)==order
    P=[0]
    for eps in chars:
        q=[1]
        for (c,m),e in zip(cyc,eps): q=pmul(q,[0,0,m] if e else [1,1,m])
        P=padd(P,q)
    return d,phi,pmul(P,tor(n-2*r))
twist=lambda form,c,m:sp.eye(form.shape[0])+m*c*(-(c.T*form))   # v+m<v,c>c, <v,c> = v^T form c = -(c^T form) v
def comps(form,cyc,eps):      # classes of extendable sections: m_k x_k in eps_k/2+Z modulo phi(Gamma); action of the inversion
    _,phi,_=fibre(form,cyc); r=len(cyc); n=form.shape[0]
    G={(0,)*r}                                             # phi(Gamma) mod 4 (it contains 2Z^r in all cases)
    while True:
        N=G|{tuple((x[k]+int(phi[k,j]))%4 for k in range(r)) for x in G for j in range(n)}
        if N==G: break
        G=N
    cand=itertools.product(*[[sp.Rational(e+2*t,2*m) for t in range(4*m)] for (c,m),e in zip(cyc,eps)])
    cl=[]
    for x in cand:
        if not any(all((a-b).is_integer for a,b in zip(x,y)) and tuple(int(a-b)%4 for a,b in zip(x,y)) in G for y in cl): cl.append(x)
    def idx(x): return next(i for i,y in enumerate(cl) if all((a-b).is_integer for a,b in zip(x,y)) and tuple(int(a-b)%4 for a,b in zip(x,y)) in G)
    return cl,[idx(tuple(-a for a in x)) for x in cl]
print("A. lattice at the strata")
g2=Space("genus 2",6,True); p6=Space("6 points",6,False); p5=Space("5 points",4,False)
data={}
for S in (g2,p6,p5):
    r=S.r; c_line,c_cross=E(r,1),E(r,3)       # order x1,w,x2,w',..: arcs e1 = x1-w, e3 = x2-w', x1-x2 = e1+e2
    B,f=S.lattice(E(r,1,2)); print(S.name,": type of Gamma",snf(f*B.T*S.J*B)[::2])
    st={'line':(E(r,1,2),[('D',c_line)])}
    if S is not p5:
        st['conic']=(E(r,1),[('Q',E(r,1))]); st['crossing']=(E(r,1,2),[('D',c_line),('D',c_cross)])
        st['deep']=(E(r,1),[('D',E(r,2)),('Q',E(r,1))])     # order x1,x2,w
    for k,(c12,cyc) in st.items():
        form,cy=S.stratum(c12,cyc)
        if k=='deep':
            g=(cy[0][0].T*form*cy[1][0])[0]; M=twist(form,*cy[0])*twist(form,*cy[1]); M4=[M**j for j in (1,2,3,4)]
            P=pmul([1,0,2],tor(S.r-2)); print("  deep: <c1,c2> =",g,"(unimodular block, splits); order of the total monodromy",1+next(j for j in range(4) if M4[j]==sp.eye(r)))
        else:
            d,phi,P=fibre(form,cy)
            print("  %s: image of v -> <v,c_k>: elementary divisors %s, %s"%(k,d,"splits over Z" if sp.prod(d)==1 else "DOES NOT SPLIT: component group of order %d"%sp.prod(d)))
        data[S.name,k]=(form,cy,P)
        iv=[inv([twist(form,*x) for x in cy],q) for q in range(r+1)]
        data[S.name,k,'inv']=iv; data[S.name,k,'extra']=padd(P,iv,-1)
        print("     fibre",P," invariants of Lambda^q",iv," rest",data[S.name,k,'extra'])
print("B. summands with smaller support (rest minus the stalks of larger supports)")
def t(q,p): return [0]*q+p
G2=data['genus 2','conic','extra']; print("genus 2: conic: rest = t^2 (1+t)^4:",G2[:7]==t(2,tor(4)),"; lines: rest 0:",not any(data['genus 2','line','extra']))
H=data['genus 2','crossing','extra']; print("  crossing: rest = t^4 (1+t)^2:",H[:7]==t(4,tor(2)),"; deep: rest = stalk of the conic part:",data['genus 2','deep','extra'][:7]==t(2,tor(4)))
print("6 points: line: rest = t^2 (1+t)^4:",data['6 points','line','extra'][:7]==t(2,tor(4)),"; conic: rest 0:",not any(data['6 points','conic','extra']))
blk=pmul([1,1,1],tor(2)); rr=padd(data['6 points','crossing','extra'],[2*x for x in t(2,blk)],-1); print("  crossing: rest minus the two line parts = t^4(1+t)^2:",rr[:7]==t(4,tor(2)),"; deep: = stalk of the line part:",data['6 points','deep','extra'][:7]==t(2,tor(4)))
print("5 points: line: rest = t^2 (1+t)^2:",data['5 points','line','extra'][:5]==t(2,tor(2)))
print("C. action of the inversion on the components (eps_k = 1: the sheet of S passes through the node)")
def par(name,k,eps):
    form,cy,_=data[name,k]; cl,pi=comps(form,cy,eps); return cl,pi
for name,k,eps in (('genus 2','conic',(1,)),('genus 2','crossing',(0,1)),('genus 2','crossing',(1,0)),('6 points','line',(0,)),('6 points','crossing',(0,0)),('5 points','line',(0,))):
    cl,pi=par(name,k,eps); print("  %s %s eps=%s: classes x = %s, inversion permutes them by %s"%(name,k,eps,cl,pi))
print("D. H^*(P^2,j_*Lambda^2)")
# bound for H^1: group generated by sigma (x1<->x2), a_j (x2 around w_j, j=1..5), w_6 = infinity; points x1,x2,w1..w5 = strands 1..7
def red(w):
    o=[]
    for x in w:
        if o and o[-1]==-x: o.pop()
        else: o.append(x)
    return tuple(o)
def art(word,rev=False):      # Artin action on the free group F_7
    im={i:(i,) for i in range(1,8)}
    def app(s,im):
        i=abs(s); g={j:(j,) for j in range(1,8)}
        if s>0: g[i]=(i,i+1,-i); g[i+1]=(i,)
        else: g[i]=(i+1,); g[i+1]=(-(i+1),i,i+1)
        def sub(w): return red([y for x in w for y in (g[x] if x>0 else tuple(-z for z in reversed(g[-x])))])
        return {j:sub(im[j]) for j in im}
    for s in (reversed(word) if rev else word): im=app(s,im)
    return tuple(im[j] for j in range(1,8))
neg=lambda w:[-x for x in reversed(w)]
bw={0:[1]}
for j in range(1,6): u=list(range(j+1,2,-1)); bw[j]=u+[2,2]+neg(u)
exp=lambda w:[y for g in w for y in (bw[abs(g)-1] if g>0 else neg(bw[abs(g)-1]))]   # letters: 1 = sigma, j+1 = a_j
rel=[([1,j,1,j],[j,1,j,1]) for j in range(2,7)]
for i,j in itertools.combinations(range(2,7),2):
    for s in (1,-1):
        l,rh=[i,s,j,-s],[s,j,-s,i]
        if art(exp(l))==art(exp(rh)): rel.append((l,rh)); break
    else: raise SystemExit("no relation")
print("  relations hold in the braid group (Artin action), both reading directions:",all(art(exp(a),v)==art(exp(b),v) for a,b in rel for v in (False,True)),", number",len(rel))
p=1000003; J=chain(6); Tw=[None]+[sp.eye(6)-E(6,i)*(E(6,i).T*J) for i in range(1,7)]
def mat(w):
    M=sp.eye(6)
    for x in w: M=M*(Tw[x] if x>0 else Tw[-x].inv())
    return M
import numpy as np
gen=[None]+[np.array(lam(mat(bw[j]),2).tolist(),dtype=object).astype(np.int64)%p for j in range(6)]
ginv=[None]+[np.array(lam(mat(bw[j]).inv(),2).tolist(),dtype=object).astype(np.int64)%p for j in range(6)]
def rank(M):
    M=M.copy()%p; r=0
    for c in range(M.shape[1]):
        k=next((i for i in range(r,M.shape[0]) if M[i,c]),None)
        if k is None: continue
        M[[r,k]]=M[[k,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,p)%p
        for i in range(M.shape[0]):
            if i!=r and M[i,c]: M[i]=(M[i]-M[i,c]*M[r])%p
        r+=1
        if r==M.shape[0]: break
    return r
I=np.eye(15,dtype=np.int64)
def fox(w):                    # f(word) as linear map of (m_1..m_6), f(g) = (g-1)m_g
    F=np.zeros((15,90),dtype=np.int64); A=I.copy()
    for x in w:
        g=abs(x)-1; k=abs(x)
        if x>0: F[:,15*g:15*g+15]=(F[:,15*g:15*g+15]+A@((gen[k]-I)%p))%p; A=A@gen[k]%p
        else: A=A@ginv[k]%p; F[:,15*g:15*g+15]=(F[:,15*g:15*g+15]-A@((gen[k]-I)%p))%p
    return F,A
rows=[]; ok=True
for a,b in rel:
    (Fa,Aa),(Fb,Ab)=fox(a),fox(b); ok&=(Aa==Ab).all(); rows.append((Fa-Fb)%p)
sol=90-rank(np.vstack(rows)); ker=sum(15-rank((gen[k]-I)%p) for k in range(1,7)); h0=15-rank(np.vstack([(gen[k]-I)%p for k in range(1,7)]))
h1=(sol-ker)-(15-h0); print("  matrices satisfy the relations:",ok,"; h^0 =",h0,"; h^1 <=",h1,"(classes on P^2-D that vanish at the generic points of D)")
chi=[3-(6*2-15+2-6),6*(2-6)+(2-6),15,6]
hh={}
for S in ('genus 2','6 points'):
    rk=[15]+[data[S,k,'inv'][2] for k in ('line','crossing','deep')]; assert rk[1]==data[S,'conic','inv'][2]
    X=sum(a*b for a,b in zip(chi,rk)); hh[S]=[1,0,X-2,0,1]; print("  %s: stalk ranks %s, Euler number %d, h^* = %s"%(S,rk,X,hh[S]))
def line_h(r,k):               # P(D_j) = P^1 with the r/2+... points: local system Lambda^2 of rank-r lattice, k nodes
    J=chain(r); ms=[sp.eye(r)-2*c*(c.T*J) for c in [E(r,*range(1,i+1)) for i in range(1,r+1)]]
    h0=inv(ms,2); X=(2-k)*comb(r,2)+k*inv(ms[:1],2); return [h0,2*h0-X,h0],X
l6,X6=line_h(4,5); print("  6 points, line D_j, Lambda^2 of the rank 4 lattice: Euler number",X6,", h^* =",l6)
# 5 points: base P^1 itself
ms=[sp.eye(4)-2*c*(c.T*chain(4)) for c in [E(4,*range(1,i+1)) for i in range(1,5)]]; h0=inv(ms,2); X=(2-5)*6+5*inv(ms[:1],2); b5=[h0,2*h0-X,h0]; print("  5 points, Lambda^2: Euler number",X,", h^* =",b5)
print("E. Betti numbers")
def cone(h,d):                 # H^p(S-0) and stalk at 0 for S = cone over P(S), dim S = d, IH^*(P(S)) = h (hard Lefschetz)
    pr=[h[i]-(h[i-2] if i>=2 else 0) for i in range(d)]; full=pr+pr[::-1]; return full,pr
def total(N,lst):
    A=[0]*(4*N); Bt=[0]*(4*N)
    for mult,q,h,d in lst:
        full,pr=cone(h,d)
        for i,x in enumerate(full): A[q+i]+=mult*x
        for i,x in enumerate(pr): Bt[q+i]+=mult*x
    assert not any(Bt[2*N+1:]); return A,Bt[:2*N+1]
P2=[1,0,1,0,1]; P1=[1,0,1]; pt=[1]
def base(N,L): return [(1,2*k,L[k],N) for k in range(N+1)]
gen2=base(3,[P2,hh['genus 2'],hh['genus 2'],P2])+[(4,3,P1,2),(4,5,P1,2)]      # G x Lambda^1, Lambda^3 of H^1(C), rank 4 each
end=[(15*2,5,pt,1)]                                                          # H x H^1(T^2) on the 15 crossing lines
six=base(3,[P2,hh['6 points'],hh['6 points'],P2])+[(6,2,P1,2),(6,4,l6,2),(6,6,P1,2),(15,4,pt,1),(15,6,pt,1)]
five=base(2,[P1,b5,P1])+[(5,2,pt,1),(5,4,pt,1)]
# known Betti numbers: genus 2 by Hitchin's fixed components: N (1,0,1,4,1,0,1) and the 16-fold cover of C (genus 17) with index 4
gt=1+16; known2=padd([1,0,1,4,1,0,1],[0]*4+[1,2*gt,1])
def test(name,N,lst,known):
    A,Bt=total(N,lst); s=padd(known,Bt,-1); r=s[2*N]
    print(" ",name); print("    M: from the list",Bt,", known",known,", difference",s[:2*N+1],"->","summand at 0 only in the middle degree" if not any(s[:2*N]) else "** CONTRADICTION **")
    seq=[known[k] for k in range(2*N-1)]+[known[2*N-1]+known[2*N]-r]; seq=seq+seq[::-1]
    print("    M-X_0: from the list",A,"; from the sequence of (M,M-X_0) with rank",r,":",seq,A==seq)
test("genus 2, WITHOUT the 15 crossing lines",3,gen2,known2)
test("genus 2, complete list",3,gen2+end,known2)
test("6 points",3,six,[1,0,7,0,23,0,49])
test("5 points",2,five,[1,0,6,0,17])
