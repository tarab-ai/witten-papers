# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). Nothing to do with cryptography, code-breaking or security.
# Referee check: the lattice Gamma = H_1(Sigma_b,Z)^- of genus 2, computed from curves drawn on the x-plane, and the local
# structure at the 15 crossings D_i n D_j (genus2.md 1.1, 1.3, 5.3).
# Sigma: y^2 = prod(x-w_j), s^2 = (x-x1)(x-x2), eta = s dx/y.  sigma: s -> -s.  Sheets (s,y) in {+-1}^2, cuts = rays going down.
import itertools, cmath, math, random
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
W=[complex(k,0.03*k*(-1)**k) for k in (0,2,4,6,8,10)]
X1=complex(0.9,0.5); X2=complex(2.95,0.62)          # x1 nearest w_1 (index 0), x2 nearest w_2 (index 1)
BR=[(X1,'s'),(X2,'s')]+[(w,'y') for w in W]
def tube(path,r):
    # closed curve = boundary of a thin tube around the polygonal arc `path`
    L=[];R=[]
    n=len(path)
    dirs=[(path[i+1]-path[i])/abs(path[i+1]-path[i]) for i in range(n-1)]
    for i in range(n):
        if i==0: d=dirs[0]; L.append(path[0]-d*r+1j*d*r); R.append(path[0]-d*r-1j*d*r)
        elif i==n-1: d=dirs[-1]; L.append(path[-1]+d*r+1j*d*r); R.append(path[-1]+d*r-1j*d*r)
        else:
            d=(dirs[i-1]+dirs[i]); d/=abs(d); c=(d.conjugate()*dirs[i]).real
            L.append(path[i]+1j*d*r/c); R.append(path[i]-1j*d*r/c)
    return R+L[::-1]                                   # anticlockwise
def lift(poly,start,times):
    # segments with sheet labels; crossing the downward ray of a branch point flips s or y
    seg=[]; s,y=start
    pts=poly*times+[poly[0]]
    for a,b in zip(pts,pts[1:]):
        cr=[]
        for p,k in BR:
            if (a.real-p.real)*(b.real-p.real)<0:
                t=(p.real-a.real)/(b.real-a.real); im=a.imag+t*(b.imag-a.imag)
                if im<p.imag: cr.append((t,k))
        cr.sort(); t0=0
        for t,k in cr+[(1,None)]:
            seg.append((a+(b-a)*t0,a+(b-a)*t,(s,y))); t0=t
            if k=='s': s=-s
            if k=='y': y=-y
    assert (s,y)==start, "curve does not close"
    return seg
def inter(A,B):
    tot=0
    for a,b,u in A:
        for c,d,v in B:
            if u!=v: continue
            D1=b-a; D2=d-c; det=D1.real*D2.imag-D1.imag*D2.real
            if abs(det)<1e-14: continue
            w=c-a; t=(w.real*D2.imag-w.imag*D2.real)/det; q=(w.real*D1.imag-w.imag*D1.real)/det
            if 0<=t<1 and 0<=q<1: tot+=1 if det>0 else -1
    return tot
# arcs (paths in the x-plane). arc x_i -> w_j: cycle = lift of the double loop; arc x1 -> x2: single loop
random.seed(1); arcs={}
def r(): return 0.05+0.02*random.random()
arcs['c  (x1-w1)']=([X1,W[0]],2); arcs["c' (x2-w2)"]=([X2,W[1]],2)
arcs['e  (x1-x2)']=([X1,1.9+.9j,X2],1); arcs['x1-w2']=([X1,1.5+.3j,W[1]],2); arcs['x2-w3']=([X2,W[2]],2)
arcs['x2-w1 above']=([X2,1.6+1.3j,.2+.7j,W[0]],2); arcs['x1-w3']=([X1,2.1+1.4j,3.7+.9j,W[2]],2)
arcs['x2-w4']=([X2,4.4+.9j,W[3]],2); arcs['x2-w5']=([X2,5+1.2j,W[4]],2); arcs['x1-w6']=([X1,2+1.9j,7+1.7j,W[5]],2)
arcs['x2-w6']=([X2,6+1.4j,W[5]],2); arcs["x1-x2 below w2"]=([X1,.9-.9j,2.9-.8j,X2],1); arcs["x1-x2 around w3"]=([X1,1.7-1.1j,4.6-.9j,4.5+.6j,X2],1)
arcs['x1-w5']=([X1,2+1.65j,6.3+1.35j,W[4]],2)
names=list(arcs); cyc=[]
for n in names:
    p,t=arcs[n]; cyc.append(lift(tube(p,r()),(1,1),t))
G=sp.Matrix(len(cyc),len(cyc),lambda i,j: inter(cyc[i],cyc[j]))
assert G==-G.T, "intersection matrix not antisymmetric"
print("1. curves:",names); print("   rank of the intersection matrix:",G.rank())
snf=smith_normal_form(G,domain=sp.ZZ); dv=sorted(abs(snf[i,i]) for i in range(len(cyc)) if snf[i,i]!=0)
print("   elementary divisors of the form on the lattice spanned by them:",dv,"(expected for Gamma: 1,1,2,2,2,2)")
ic,icp=0,1
print("2. <c,c'> =",G[ic,icp],"; <v,c> :",list(G[:,ic]),"; <v,c'>:",list(G[:,icp]))
print("   <v,c> = <v,c'> mod 2 for every v:",all((G[i,ic]-G[i,icp])%2==0 for i in range(len(cyc))),"; c, c' independent:",sp.Matrix.hstack(G[:,ic],G[:,icp]).rank()==2)
M=sp.Matrix.hstack(G[:,ic],G[:,icp]); s=smith_normal_form(M,domain=sp.ZZ)
print("   component group of the fibre over D_1 n D_2 = Z^2/{(<v,c>,<v,c'>)}: elementary divisors",[abs(s[0,0]),abs(s[1,1])],"-> order",abs(s[0,0]*s[1,1]))
for nm,k in (("generic point of D_1",ic),):
    g=0
    for i in range(len(cyc)): g=math.gcd(g,int(G[i,k]))
    print("   the same for one line,",nm,": order",g)
# purely algebraic version: in a symplectic form of type (1,2,2) two independent orthogonal classes c,c' that are odd (some <v,c> odd) agree mod 2 as functionals
J=sp.diag(1,2,2); bad=0; cnt=0
for a in itertools.product((0,1),repeat=6):
    for b in itertools.product((0,1),repeat=6):
        fa=(a[0],a[3]); fb=(b[0],b[3])               # the form mod 2 sees only the first hyperbolic plane
        if fa!=(0,0) and fb!=(0,0) and (fa[0]*fb[1]-fa[1]*fb[0])%2==0:
            cnt+=1; bad+=fa!=fb
print("3. type (1,2,2), all odd c,c' mod 2 with <c,c'> even:",cnt,"pairs, functionals different mod 2 in",bad)
# 4. cohomology of the local fibre: chain of spheres, product of two, divided by a lattice L in Z^2.
def betti_quot(L):   # L = list of generators of a finite-index sublattice of Z^2; cells: product cells of (0-cell n, 1-cell l_n: n->n+1, 2-cell s_n, boundary 0)
    H=sp.Matrix(L).T; d=abs(H.det()); Hi=H.inv()
    reps=[]
    def red(v):
        w=Hi*sp.Matrix(v); f=sp.Matrix([sp.floor(t) for t in w]); u=sp.Matrix(v)-H*f; return tuple(u)
    for i in range(8):
        for j in range(8):
            u=red((i,j))
            if u not in reps: reps.append(u)
    assert len(reps)==d
    cells={}
    for a in range(3):
        for b in range(3): cells.setdefault(a+b,[]).extend((a,b,r) for r in reps)
    bd={}
    for k in range(1,5):
        A=sp.zeros(len(cells[k-1]),len(cells[k])); idx={c:i for i,c in enumerate(cells[k-1])}
        for jx,(a,b,r) in enumerate(cells[k]):
            if a==1:
                A[idx[(0,b,red((r[0]+1,r[1])))],jx]+=1; A[idx[(0,b,r)],jx]-=1
            if b==1:
                sg=(-1)**a; A[idx[(a,0,red((r[0],r[1]+1)))],jx]+=sg; A[idx[(a,0,r)],jx]-=sg
        bd[k]=A
    rk={k:bd[k].rank() for k in bd}; rk[0]=0; rk[5]=0
    for k in range(1,4): assert (bd[k]*bd[k+1]).is_zero_matrix
    return [len(cells[k])-rk[k]-rk[k+1] for k in range(5)]
prod=betti_quot([(1,0),(0,1)]); dbl=betti_quot([(1,1),(2,0)]); six=betti_quot([(2,0),(0,2)])
print("4. Betti numbers: I_1 x I_1",prod,"; true local fibre in genus 2 (index 2 cover, L = {m+n even})",dbl,"; I_2 x I_2 (6 points)",six)
print("   extra class at the genus 2 crossings (not in j_*Lambda^k Gamma^*):",[a-b for a,b in zip(dbl,prod)],"in degrees 0..4, times H^*(T^2)")
# 5. bookkeeping of the Betti numbers of M (genus 2). stalks at 0: B: primitive part of IH(P^2,Lambda^k); Q: G x Lambda^odd H^1(C); lines: H x H^1(T^2)
b=[0]*13
for k,ih in ((0,(1,1)),(2,(1,2)),(4,(1,2)),(6,(1,1))):
    b[k]+=ih[0]; b[k+2]+=ih[1]-ih[0]
wo=b[:]; 
for j in (1,3): wo[2+j]+=4
w=wo[:]; w[5]+=15*2
print("5. H^k(M), k=0..6, from B and Q only:",wo[:7],"; with the 15 lines:",w[:7],"; known (Hitchin 1987): [1, 0, 1, 4, 2, 34, 2]")
