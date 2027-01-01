# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of magnetic
# monopoles on R^3 (generalised Sen conjecture). It has nothing to do with cryptography, code-breaking or security.
# REFEREE CHECK of Lemma 6.7 and Corollary 1.2 in type B2=C2 (not simply laced), independent of the paper's argument.
# M_m = based maps P^1 -> Sp(4)/B of degree m=(m1,m2), m1 at the LONG simple root (degree of the isotropic plane in Lambda^2),
# m2 at the SHORT one (degree of the line in C^4).  We enumerate all points over F_Q and sum the quadratic character of the
# invertible function F of torus weight m* = m1 a1 + 2 m2 a2,  F = Res(q1,p1) Res(q2,p2)^2 / Res(q1,q2)^2.
# Where q1,q2 have a common zero, F is computed after moving the map by the unipotent group N(F_Q) (F is N-invariant; tested).
# Prediction (value at Q=1 of sum/(Q(Q-1))): trivial character 1 iff m = k*coroot; quadratic character 1 iff m=k*coroot and m*/2 in Q.
import itertools, sys, random
def trim(f):
    f=list(f)
    while f and f[-1]==0: f.pop()
    return f
def mul(f,g,Q):
    if not f or not g: return []
    r=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        if x:
            for j,y in enumerate(g): r[i+j]=(r[i+j]+x*y)%Q
    return trim(r)
def add(f,g,Q,c=1):
    n=max(len(f),len(g)); return trim([((f[i] if i<len(f) else 0)+c*(g[i] if i<len(g) else 0))%Q for i in range(n)])
def mod(f,g,Q):
    f=trim(f); inv=pow(g[-1],-1,Q)
    while len(f)>=len(g):
        c=f[-1]*inv%Q; s=len(f)-len(g)
        for i,y in enumerate(g): f[i+s]=(f[i+s]-c*y)%Q
        f=trim(f)
    return f
def gcd(f,g,Q):
    f,g=trim(f),trim(g)
    while g: f,g=g,mod(f,g,Q)
    return f
def res(q,f,Q):      # prod_{q(x)=0} f(x), q monic: norm by Euclid
    q=trim(q); f=mod(f,q,Q) if len(q)>1 else [1]
    if len(q)==1: return 1
    if not f: return 0
    if len(f)==1: return pow(f[0],len(q)-1,Q)
    # Res(q,f) = (-1)^(dq*df) lead(f)^(dq) Res(f/lead, q)
    dq,df=len(q)-1,len(f)-1; l=f[-1]; inv=pow(l,-1,Q); fm=[x*inv%Q for x in f]
    return pow(-1,dq*df)*pow(l,dq,Q)*res(fm,q,Q)%Q
IDX=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def solve(rows,n,Q):  # affine solutions of rows*(x,1)=0; returns particular + basis or None
    M=[r[:] for r in rows]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]%Q),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; inv=pow(M[r][c],-1,Q); M[r]=[x*inv%Q for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]%Q: k=M[i][c]; M[i]=[(x-k*y)%Q for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    if any(M[i][n]%Q for i in range(r,len(M))): return None
    free=[c for c in range(n) if c not in piv]; x0=[0]*n
    for i,c in enumerate(piv): x0[c]=(-M[i][n])%Q
    B=[]
    for f in free:
        b=[0]*n; b[f]=1
        for i,c in enumerate(piv): b[c]=(-M[i][f])%Q
        B.append(b)
    return x0,B
def bivectors(v,d1,Q):   # P with P12 monic deg d1, others lower, P14+P23=0, v^P=0, Pluecker, no common zero
    n=5*d1               # unknown: P12,P13,P14,P24,P34 low coefficients
    var={(0,1):(0,1),(0,2):(1,1),(0,3):(2,1),(1,2):(2,-1),(1,3):(3,1),(2,3):(4,1)}
    rows=[]
    for i,j,k in itertools.combinations(range(4),3):
        L=max(len(x) for x in v)+d1
        eq=[[0]*(n+1) for _ in range(L)]
        for s,a,(b,c) in ((1,i,(j,k)),(-1,j,(i,k)),(1,k,(i,j))):
            w,sg=var[(b,c)]
            for e,x in enumerate(v[a]):
                for t in range(d1): eq[e+t][w*d1+t]=(eq[e+t][w*d1+t]+s*sg*x)%Q
                if (b,c)==(0,1): eq[e+d1][n]=(eq[e+d1][n]+s*x)%Q
        rows+=eq
    S=solve(rows,n,Q)
    if S is None: return
    x0,B=S
    for co in itertools.product(range(Q),repeat=len(B)):
        x=x0[:]
        for c,b in zip(co,B):
            if c: x=[(p+c*q)%Q for p,q in zip(x,b)]
        P12=x[:d1]+[1]; P13,P14,P24,P34=[trim(x[k*d1:(k+1)*d1]) for k in range(1,5)]
        P23=[(-y)%Q for y in P14]
        pl=add(add(mul(P12,P34,Q),mul(P13,P24,Q),Q,-1),mul(P14,P23,Q),Q)
        if pl: continue
        g=P12
        for h in (P13,P14,P24,P34):
            g=gcd(g,h,Q)
        if len(g)>1: continue
        yield [P12,P13,P14,P23,P24,P34]
def group(Q):            # N(F_Q): products of root subgroups of Sp4 acting on (e1,e2,f2,f1), form e1^f1+e2^f2
    I=lambda:[[int(i==j) for j in range(4)] for i in range(4)]
    def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(4))%Q for j in range(4)] for i in range(4)]
    G=[]
    for a,b,c,d in itertools.product(range(Q),repeat=4):
        X=I(); X[0][1]=a; X[2][3]=(-a)%Q      # short e1-e2
        Y=I(); Y[1][2]=b                      # long 2e2
        W=I(); W[0][2]=c; W[1][3]=c           # short e1+e2
        U=I(); U[0][3]=d                      # long 2e1
        G.append(mm(mm(X,Y),mm(W,U)))
    J=[[0,0,0,1],[0,0,1,0],[0,-1,0,0],[-1,0,0,0]]
    for g in G[:50]:
        T=[[sum(g[k][i]*J[k][l]*g[l][j] for k in range(4) for l in range(4))%Q for j in range(4)] for i in range(4)]
        assert T==[[x%Q for x in r] for r in J]
    return G
def act(g,v,P,Q):
    nv=[[] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if g[i][j]: nv[i]=add(nv[i],v[j],Q,g[i][j])
    # only P12 and P13 are needed
    out=[]
    for (i,j) in ((0,1),(0,2)):
        r=[]
        for t,(k,l) in enumerate(IDX):
            c=(g[i][k]*g[j][l]-g[i][l]*g[j][k])%Q
            if c: r=add(r,P[t],Q,c)
        out.append(r)
    return nv,out
def F(v,q1,p1,Q):
    q2,p2=v[0],v[1]; r=res(q1,q2,Q)
    if r==0: return None
    return res(q1,p1,Q)*pow(res(q2,p2,Q),2,Q)*pow(r*r,-1,Q)%Q
def run(d1,d2,Q):
    G=group(Q); random.seed(1); tot=0; S=0; moved=0; bad=0; tested=0; zero=0; hist={}
    chi=lambda x: 1 if pow(x,(Q-1)//2,Q)==1 else -1
    # translation: fix the coefficient of z^(d2-1) in v1 to be 0 (needs d2 invertible); multiply by Q
    assert d2%Q
    lowv=[range(Q)]*(d2-1)+[range(Q)]*(3*d2)
    for co in itertools.product(*lowv):
        v=[list(co[:d2-1])+[0,1]]+[trim(co[d2-1+k*d2:d2-1+(k+1)*d2]) for k in range(3)]
        g=v[0]
        for h in v[1:]: g=gcd(g,h,Q)
        if len(g)>1: continue
        for P in bivectors(v,d1,Q):
            tot+=1
            f=F(v,P[0],P[1],Q)
            if f is None or random.random()<0.02:
                vals=set()
                for t in range(60 if f is not None else 400):
                    h=random.choice(G); nv,(q1,p1)=act(h,v,P,Q); y=F(nv,q1,p1,Q)
                    if y is not None: vals.add(y)
                    if len(vals) and f is None and t>40: break
                if f is None:
                    moved+=1
                    if not vals: bad+=1; continue
                    assert len(vals)==1; f=vals.pop()
                else:
                    tested+=1; assert vals<={f}
            if f==0: zero+=1; continue
            S+=chi(f); hist[f]=hist.get(f,0)+1
    return tot*Q,S*Q,moved*Q,bad*Q,tested*Q,zero*Q,{k:hist[k]*Q for k in sorted(hist)}
def formula(m,Q):        # coefficient of z^m in prod over coroots (1-Q^h z^c)/(1-Q^(h+1) z^c), h=height
    cor=[(1,0),(0,1),(1,1),(2,1)]; A={(0,0):1}
    for c in cor:
        h=sum(c); B={}
        for (a,b),x in A.items():
            k=0
            while a+k*c[0]<=m[0] and b+k*c[1]<=m[1]:
                w=1 if k==0 else (Q**(h+1)-Q**h)*Q**((h+1)*(k-1))
                key=(a+k*c[0],b+k*c[1]); B[key]=B.get(key,0)+x*w; k+=1
        A=B
    return A.get(tuple(m),0)
if __name__=="__main__":
    jobs=[((1,0),0)]
    for m,Q in (((1,1),3),((1,1),5),((1,1),7),((2,1),3),((2,1),5),((2,1),7),((1,2),5),((2,2),3)):
        t,S,mv,bad,te,ze,h=run(m[0],m[1],Q)
        n=Q*(Q-1)
        print(f"m={m} (long,short) Q={Q}: maps {t}, formula {formula(m,Q)}, /(Q(Q-1)) = {t//n}; needed N-move {mv}, not reachable {bad}, N-invariance tested on {te}, F=0: {ze}")
        print(f"     quadratic character sum {S}, /(Q(Q-1)) = {S/n};  number of points with F=x: {h}",flush=True)
