"""Subject: flavour symmetry of 6d gauge theories (mathematical physics); nothing here concerns cryptography.
The U(1) factors of all 139 theories, computed from the matter content, against the centre of the centraliser of rho in E8.
Physics.  Every charged hypermultiplet in a complex representation, and every U(1) in the commutant of the gauge algebra in the E8 of an empty -1 curve,
gives a candidate U(1). A combination is a symmetry if its mixed anomaly U(1) x su(n)^3 vanishes for each su(n), n>=3 (Apruzzi-Fazzi-Heckman-Rudelius-Zhang
2001.10549); E8 has no independent quartic Casimir, so -1 curves do not contribute. su2 on a -2 curve has flavour so(7), or g2 next to an empty -2 curve
(same paper, sec. 4): a bifundamental su3-su2 of charge x forces charge -3x on the remaining doublet; next to an empty -2 curve, and for su4-su2, there is no U(1).
Level form.  Curve i couples to m_i(q) = 1/2 sum T(R) q^2 (T = 1 for the fundamental of su(n)), or |xi|^2/2 for a -1 curve with U(1) direction xi in E8.
The level at the e8 curve is sum_i m_i(q) det(curves left of i), the rule used for the simple factors.
Mathematics.  The same form is |xi|^2/2 on the centre of the centraliser. The normalisation of the charge is not fixed, so forms are compared over Q
(for one U(1): equal up to a rational square)."""
import sys,io,contextlib,pathlib,itertools
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'all-rows'))
with contextlib.redirect_stdout(io.StringIO()): from final import *
from homs import *
import sympy as sp                 # after the imports above, which define a function sp
half=sp.Rational(1,2)
# U(1)'s in the commutant of the two neighbours in E8: matrix of |xi|^2/2. Lattice = orthogonal complement in the E8 root lattice.
COMM={('e6','su2'):[[3]],('so9','su3'):[[6]],('so10','su3'):[[6]],('g2','so7'):[[2]],('so8','su3'):[[2,1],[1,2]]}
def physics(nd,ed,e):
    N=len(nd); nb=[[] for _ in nd]
    for x,y in ed: nb[x].append(y); nb[y].append(x)
    par={e:None}; q=[e]
    for x in q:
        for y in nb[x]:
            if y not in par: par[y]=x; q.append(y)
    def lev(i):
        p=set(); x=i
        while x is not None: p.add(x); x=par[x]
        return det(nd,ed,set(range(N))-p)
    al=[a for _,a in nd]; k=lambda i:int(al[i][2:]); emp=lambda i:[y for y in nb[i] if al[y] is None and nd[y][0]==2]
    K=[]; abj=[]                                   # K: blocks of the level form; abj: rows {variable: coefficient}
    A={i:{} for i in range(N) if al[i] and al[i][:2]=='su' and k(i)>=3}
    var=0
    def new(M):
        nonlocal var
        K.append(sp.Matrix(M)); s=var; var+=len(M); return s
    for x,y in ed:                                 # bifundamentals of su(a), su(b) on -2 curves
        if not(al[x] and al[y] and al[x][:2]=='su' and al[y][:2]=='su' and nd[x][0]==nd[y][0]==2): continue
        a,b=k(x),k(y)
        if a<b: x,y,a,b=y,x,b,a
        if b>=3:
            v=new([[half*b*lev(x)+half*a*lev(y)]]); A[x][v]=b; A[y][v]=-a
        elif a==3:
            if emp(y): continue
            free=4-3-sum(k(z) for z in nb[y] if z!=x and al[z] and al[z][:2]=='su'); assert free==1,(nd,ed)
            v=new([[half*2*lev(x)+half*(3+9)*lev(y)]]); A[x][v]=2
        else: assert a==4 or a==2,(a,b)
    for i,(n,a) in enumerate(nd):
        if i==e or a is None and n!=1: continue
        g=[al[j] for j in nb[i] if al[j]]
        if a is None:
            if 'e8' in g: continue
            M=COMM.get(tuple(sorted(g)))
            if M: new([[lev(i)*z for z in r] for r in M])
        elif a[:2]=='su' and k(i)>=3 and n==2:
            f=2*k(i)-sum(int(z[2:]) for z in g if z[:2]=='su')-len(emp(i)); assert f>=0
            if f: v=new([[half*f*lev(i)]]); A[i][v]=f
        elif a[:2]=='sp':
            r=16+4*k(i)-len(emp(i))-sum(8 if z in('so7','so8') else 7 if z=='g2' else int(z[2:]) for z in g)
            if r==2: new([[half*lev(i)]])
        elif a=='so10' and n<4: assert n==3; new([[half*4*lev(i)]])
        elif a=='e6' and n<6: new([[half*6*(6-n)*lev(i)]])
        elif a=='e7' and n==6: new([[half*12*lev(i)]])
    if not var: return sp.zeros(0,0)
    F=sp.diag(*K); R=sp.Matrix([[A[i].get(j,0) for j in range(var)] for i in A]) if A else sp.zeros(0,var)
    B=R.nullspace() if R.rows else [sp.eye(var)[:,j] for j in range(var)]
    if not B: return sp.zeros(0,0)
    B=sp.Matrix.hstack(*B); return B.T*F*B
GS=sp.Matrix(G.tolist())
def centres():
    """|xi|^2/2 on the lattice {xi in the coweight lattice: xi orthogonal to L and to the roots of the centraliser}, for every class of maps"""
    I=np.eye(8,dtype=int); out={}
    for rk in range(9):
        for J in itertools.combinations(range(8),rk):
            B=[I[i] for i in J]; cs=comps(B); typ='+'.join(sorted(shape(B,c)[0]+str(len(c)) for c in cs)) or '0'
            if any(shape(B,c)[0]=='E' for c in cs): continue
            for ch in itertools.product(*[choices(B,c) for c in cs]):
                if (typ,tuple(sorted(l for l,_ in ch))) in seen: continue
                seen.add((typ,tuple(sorted(l for l,_ in ch))))
                d={}
                for _,x in ch: d.update(x)
                w=[np.rint(solve(B,[d[i][j] for i in range(rk)])).astype(int) if rk else np.zeros(8,int) for j in(0,1)]
                m=mult(Counter([(ip(r,w[0]),ip(r,w[1])) for r in coef]+[(0,0)]*8)); ct,_=centraliser(B,*w); c=(ip(w[0],w[0])//2+49*(ip(w[1],w[1])//2))%120
                M=np.array(B).reshape(-1,8); P=np.linalg.inv((M@G@M.T).astype(float)) if rk else None; spc=defaultdict(list)
                for r in coef: spc[tuple(np.round((r-((M@G@r)@P@M if rk else 0))*5040).astype(int))].append(r)
                rows=[list(b) for b in B]
                for p,rs in spc.items():
                    if any(p) and mult(Counter((ip(r,w[0]),ip(r,w[1])) for r in rs))[0]: rows.append([sp.Rational(int(z),5040) for z in p])
                Z=(sp.Matrix(rows)*GS).nullspace() if rows else []
                if rows and Z:
                    Z=sp.Matrix.hstack(*[z*sp.ilcm(*[t.q for t in z])/sp.igcd(*[t*sp.ilcm(*[s.q for s in z]) for t in z]) for z in Z]); out[(typ,tuple(m),c,tuple(ct))]=Z.T*GS*Z/2
    return out
def sqfree(x):
    x=sp.Rational(x); y=x.p*x.q; r=1
    for p,k in sp.factorint(abs(y)).items():
        if k%2: r*=p
    return r if y>0 else -r
def hilbert(a,b,p):
    def sp_(x):
        k=0
        while x%p==0: x//=p; k+=1
        return k,x
    (i,u),(j,v)=sp_(a),sp_(b)
    if p==2: return (-1)**(((u-1)//2)*((v-1)//2)+i*((v*v-1)//8)+j*((u*u-1)//8))
    leg=lambda t:1 if pow(t%p,(p-1)//2,p)==1 else -1
    return (-1)**(i*j*((p-1)//2))*leg(u)**j*leg(v)**i
def cls(M):
    """complete invariant of a positive form over Q of rank 1 or 2"""
    if M.rows==0: return ()
    if M.rows==1: return (sqfree(M[0,0]),)
    a=sqfree(M[0,0]); b=sqfree(M.det()/M[0,0]); return (sqfree(a*b),tuple(p for p in sorted({2}|set(sp.primefactors(a))|set(sp.primefactors(b))) if hilbert(a,b,p)==-1))
if __name__=='__main__':
    seen=set(); C=centres(); cnt=form=0; tot=0; pc=[]
    for i,((r,b),h_) in enumerate(zip(L,H)):
        nd,ed,e=b; x=HM[h_[0]]; M=physics(nd,ed,e); u=x['u1']; cnt+=M.rows==u
        if M.rows!=u: print('  NUMBER DIFFERS',i,r,show(*b),'matter gives',M.rows,'centraliser',u)
        if u:
            Z=C[(x['levi'],tuple(x['m']),int(x['c']),tuple(x['cent']))]; tot+=1; pc.append((cls(M),cls(Z))); ok=M.rows==Z.rows and cls(M)==cls(Z); form+=ok
            print({19:'19*',137:'A',138:'B'}.get(i,i),r,'physics',M.tolist(),'centraliser',Z.tolist(),'class',cls(M),cls(Z),'agree' if ok else '<<< DIFFERENT')
    print('number of U(1) factors agrees:',cnt,'of',len(L)); print('level form agrees over Q:',form,'of',tot)
    one=[x for x in pc if len(x[0])==1]; print('control: among the',len(one),'theories with one U(1), a theory and the centraliser of a different one agree in',sum(a[0]==b[1] for i,a in enumerate(one) for j,b in enumerate(one) if i!=j),'of',len(one)*(len(one)-1),'pairs')
