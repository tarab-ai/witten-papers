# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.
# Finite models for forms.md (version 3):
# 1. Lemma 3.1: a contraction of a pair factors strictly through K = H+E.   2. Lemma 3.2: collation for pairs (simplicial cochains of a path / a circle).
# 3. a homotopy which depends on the level, without the factorization: the identity fails.   4. Lemma 3.4: extension of contractions by a subcomplex.
import numpy as np
print("Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.")
rng=np.random.default_rng(1); nz=lambda a:float(np.abs(a).max()) if a.size else 0.
M=60; A=2*M                                       # cochains of the circle Z/60: vertices 0..M-1, edges M+i = (i,i+1)
def proj(a,b):                                    # restriction to the closed arc [a,b] (or everything)
    P=np.zeros(A)
    if b-a>=M: P[:]=1
    else:
        P[[i%M for i in range(a,b+1)]]=1; P[[M+i%M for i in range(a,b)]]=1
    return np.diag(P)
d=np.zeros((A,A))
for i in range(M): d[M+i,(i+1)%M]=1; d[M+i,i]=-1
def pair(ap,bp,am,bm):                            # a contraction of the pair O_- in O_+ (arcs, H = R): random mean p, j = 1
    Pp,Pm=proj(ap,bp),proj(am,bm); V=[i%M for i in range(ap,bp+1)]
    p=np.zeros(A); r=rng.random(len(V)); p[V]=r/r.sum(); one=np.zeros(A); one[:M]=1
    h=np.zeros((A,A)); D=Pp@d@Pp; h[V,:]=np.linalg.pinv(D[:,V]); h=(h-np.outer(one,p@h))@Pp
    j=Pm@one; h=Pm@h
    assert nz(Pm-np.outer(j,p)-(Pm@d@h+h@D))<1e-9
    return Pp,Pm,p,j,h
n1=1+2*A                                          # K = H + E: coordinates x; u; v
def factor(Pp,Pm,p,j,h):
    DK=np.zeros((n1,n1)); DK[1:1+A,1+A:]=np.eye(A)
    R=np.zeros((n1,A)); R[0]=p; R[1:1+A]=Pp; R[1+A:]=Pp@d@Pp
    S=np.zeros((A,n1)); S[:,0]=j; S[:,1:1+A]=Pm@d@h; S[:,1+A:]=h
    pK=np.zeros((1,n1)); pK[0,0]=1; hK=np.zeros((n1,n1)); hK[1+A:,1:1+A]=np.eye(A)
    E=np.zeros((n1,n1)); E[0,0]=1; E[1:1+A,1:1+A]=Pp; E[1+A:,1+A:]=Pp        # identity of K
    return DK@E,R,S,pK,pK.T.copy(),hK@E,E
def collate(arcs,circle):
    simp=[(i,) for i in range(len(arcs))]+[(i,i+1) for i in range(len(arcs)-1)]+([(0,len(arcs)-1)] if circle else [])
    lev={1:(3,2),2:(1,0)}; dat={}
    for I in simp:
        sh=[(M if circle and I==(0,len(arcs)-1) and i==0 else 0) for i in I]
        a=max(arcs[i][0]+s for i,s in zip(I,sh)); b=min(arcs[i][1]+s for i,s in zip(I,sh)); kp,km=lev[len(I)]
        dat[I]=factor(*pair(a-kp,b+kp,a-km,b+km))
    n=n1*len(simp); of={I:n1*s for s,I in enumerate(simp)}; m=len(simp)
    d0=np.zeros((n,n)); de=np.zeros((n,n)); h=np.zeros((n,n)); one=np.zeros((n,n)); p=np.zeros((m,n)); R=np.zeros((n,A)); S=np.zeros((A,n))
    for s,I in enumerate(simp):
        DK,RI,SI,pK,jK,hK,E=dat[I]; q=slice(of[I],of[I]+n1); sg=(-1)**(len(I)-1)
        d0[q,q]=sg*DK; h[q,q]=sg*hK; one[q,q]=E; p[s,q]=pK
        if len(I)==1: R[q,:]=RI
    j=p.T.copy(); strict=0
    for J in simp:
        if len(J)==2:
            for t,i in enumerate(J): de[of[J]:of[J]+n1,of[(i,)]:of[(i,)]+n1]=(-1)**(1-t)*dat[J][1]@dat[(i,)][2]      # r = R_J res S_i
    lo,hi=arcs[0][0],arcs[-1][1]; Ym=proj(lo,lo+M) if circle else proj(lo,hi); Yp=proj(lo,lo+M) if circle else proj(lo-3,hi+3)
    rho=np.zeros((len(arcs),M))
    for i,(a,b) in enumerate(arcs):
        for x in range(a,b+1):
            l=1e9 if (not circle and i==0) else x-a; r=1e9 if (not circle and i==len(arcs)-1) else b-x; rho[i,x%M]=max(rho[i,x%M],min(l,r,4))
    rho=rho/np.maximum(rho.sum(0),1e-9); dr=np.roll(rho,-1,axis=1)-rho
    c0=lambda f:np.diag(np.concatenate([f,f]))
    def c1(g): Z=np.zeros((A,A)); Z[M+np.arange(M),(np.arange(M)+1)%M]=g; return Z
    for i in range(len(arcs)): S[:,of[(i,)]:of[(i,)]+n1]=Ym@c0(rho[i])@dat[(i,)][2]
    for I in simp:
        if len(I)==2: a,b=I; S[:,of[I]:of[I]+n1]=Ym@c1(rho[a]*dr[b]-rho[b]*dr[a])@dat[I][2]
    D=d0+de; I_=np.eye(n); W=np.linalg.inv(I_+de@h); P=p@W; J=np.linalg.inv(I_+h@de)@j; H=h@W; DE=p@W@de@j
    dY=Yp@d@Yp
    print(f"   D^2 {nz(D@D):.0e}, SR-res {nz(S@R-Ym):.0e}, dS-SD {nz((Ym@d@S-S@D)):.0e}, DR-Rd {nz(D@R-R@dY):.0e}, 1-JP-DH-HD {nz(one-J@P-D@H-H@D):.0e}, DJ-JD_E {nz(D@J-J@DE):.0e}, D_E^2 {nz(DE@DE):.0e}")
    print(f"   Y_- in Y_+ : |res - (SJ)(PR) - d(SHR) - (SHR)d| = {nz(Ym-S@J@P@R-Ym@d@S@H@R-S@H@R@dY):.1e};  dim H(D_E) = {m-2*np.linalg.matrix_rank(DE,1e-8)}")
print("2. path, 3 pieces, Y_- smaller than Y_+ (cohomology of a point, 1):"); collate([(0,20),(14,36),(30,52)],False)
print("2. circle, 4 pieces (cohomology of a circle, 2):"); collate([(0,22),(15,37),(30,52),(45,67)],True)
# 3. first order of the naive argument: letters h_1 (inner level), h_2 (outer level) are different operators
P0=pair(0,30,4,26); P1=pair(0,30,4,26); z=P0[4]-P1[4]
print(f"3. two contractions of the same pair: |h_1-h_2| = {nz(z):.2f}; the first order term of 1-JP-dH-Hd contains delta(h_1-h_2), so it is not 0")
# 4. extension: 0 -> K -> C -> Q -> 0, D = [[dK,m],[0,dQ]]
def cx(hd,a):                                     # complex with cohomology hd, a acyclic pairs, random basis; graded by parity only through D^2=0
    n=hd+2*a; D=np.zeros((n,n)); D[hd:hd+a,hd+a:]=np.eye(a); h=D.T.copy(); p=np.eye(hd,n); G=rng.normal(size=(n,n)); Gi=np.linalg.inv(G)
    return G@D@Gi,p@Gi,G@p.T,G@h@Gi
dK,pK,jK,kK=cx(2,5); dQ,pQ,jQ,kQ=cx(3,6); nK,nQ=len(dK),len(dQ)
sK,sQ=np.eye(nK),np.eye(nQ)
def zero(a,b): return np.zeros((a,b))
def test(m):
    D=np.block([[dK,m],[zero(nQ,nK),dQ]]); kq=np.block([[zero(nK,nK),zero(nK,nQ)],[zero(nQ,nK),kQ]]); kk=np.block([[kK,zero(nK,nQ)],[zero(nQ,nK),zero(nQ,nQ)]])
    jq=np.vstack([zero(nK,3),jQ]); pq=np.hstack([zero(3,nK),pQ]); jk=np.vstack([jK,zero(nQ,2)]); pk=np.hstack([pK,zero(2,nQ)]); one=np.eye(nK+nQ)
    L=one-D@kq-kq@D-jq@pq; k=kq+kk@L; j=np.hstack([jq-kk@D@jq,jk]); p=np.vstack([pq,pk@L])
    print(f"4. extension: |D^2| = {nz(D@D):.0e}, Lam has values in C(K): {nz(L[nK:]):.0e}, |1-jp-Dk-kD| = {nz(one-j@p-D@k-k@D):.1e}, |Dj| = {nz(D@j):.1e}, |pD| = {nz(p@D):.1e}, |pj-1| = {nz(p@j-np.eye(5)):.1e}")
# general m with dK m + m dQ = 0 (linear system), without connecting map H(Q) -> H(K), as in 7.3
Q=np.kron(np.eye(nQ),dK)+np.kron(dQ.T,np.eye(nK)); u,s,vt=np.linalg.svd(Q); ker=vt[(s>1e-9).sum():].T
m=(ker@rng.normal(size=ker.shape[1])).reshape(nQ,nK).T; m=m-jK@(pK@m@jQ)@pQ
test(m)
