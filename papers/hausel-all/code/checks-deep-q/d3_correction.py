# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on Hitchin's
# moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.
# deep-q.md, Sections 1, 3: degrees and exponents.  N=n+delta, k=2delta-1 on the shell, i+i'=2N.
# 1. e<=0 for zeta_i in H^{2delta-1}(Sh)  <=>  e>=1 for the dual class in H^{2N}(Bo); K <-> no partner; exponent sum = n+1.
for g in range(2,9):
    for lab,n,delta in (("Q_K",g,2*g-3),("Q_L",g-1,2*g-2)):
        N=n+delta; assert N==3*g-3
        for i in range(0,2*N+1):
            ip=2*N-i; e=delta+i-(2*delta-1); ep=delta+ip-2*N
            assert (e<=0)==(ep>=1)
            if ep>=1: assert ip>=N+n+1 and (N+i-(2*delta-1))+(ip-N-n)==n+1
        assert delta+(2*N-delta)-2*N==0 and 2*N-delta==N+n and N+delta-2*delta==n     # K in H^{2N}: e=0, i'=N+n; K_0: exponent n
print("1. degrees and exponents: right for g=2..8, Q_K and Q_L")
# 2. The number of components of the fibre (rank of H_c^{2delta}) against sum of IC stalks + 1, at simple zeros:
#    stalk H^m(IC(Lambda^{2N-m})), m<=delta-1, dual to E_{i'}, i'=2N-m, of the normal crossing degeneration with vanishing cycles c_k
#    (Cattani-Kaplan-Schmid complex: + N_I Lambda, |I|=m). Lattice = span of a_k, b_k (k=1..nu) for Q_L; Q_K: quotient/sub by sum.
import itertools, sympy as sp
def ext(p,idx): return list(itertools.combinations(range(idx),p))
def nmat(c,dual,p,dim):        # N v = <v,c> c on V, extended as a derivation to Lambda^p; matrix over Q
    E=ext(p,dim); pos={e:i for i,e in enumerate(E)}; A=sp.zeros(dim,dim)
    for i in range(dim):
        for j in range(dim): A[i,j]=c[i]*dual[j]
    M=sp.zeros(len(E),len(E))
    for col,e in enumerate(E):
        for t in range(p):
            for i in range(dim):
                if A[i,e[t]]!=0:
                    f=list(e); f[t]=i
                    if len(set(f))<p: continue
                    sg=1; f2=sorted(f)
                    perm=[f.index(x) for x in f2]
                    for a in range(p):
                        for b in range(a): sg*= -1 if perm[b]>perm[a] else 1
                    M[pos[tuple(f2)],col]+=sg*A[i,e[t]]
    return M
def stalk(cs,duals,p,dim,m):
    if p<0 or p>2*dim: return 0
    nu=len(cs); Ns=[nmat(c,d,p,dim) for c,d in zip(cs,duals)]; L=len(ext(p,dim))
    def NI(I):
        M=sp.eye(L)
        for k in I: M=Ns[k]*M
        return M
    def cx(m): return list(itertools.combinations(range(nu),m))
    # complex C^m = + N_I Lambda; differential on images: N_I v -> +-N_{I+k} v. cohomology dim = via ranks on images
    def images(m): return [NI(I) for I in cx(m)]
    def rk_d(m):
        src=cx(m); tgt=cx(m+1)
        if not tgt: return 0
        rows=[]
        B=sp.zeros(L*len(tgt),L*len(src))
        for a,I in enumerate(src):
            NIm=NI(I)
            for k in range(nu):
                if k in I: continue
                J=tuple(sorted(I+(k,))); b=tgt.index(J); sg=(-1)**J.index(k)
                B[L*b:L*b+L,L*a:L*a+L]+=sg*Ns[k]*NIm
        return B.rank()
    dimC=sum(M.rank() for M in images(m))
    return dimC-rk_d(m)-(rk_d(m-1) if m>0 else 0)
def model(kind,nu):
    # V=H^1(Sigma)^-, vanishing part only. Q_L: V=+(a_k,b_k). Q_K: a in Q^nu/(1,..,1)... use basis: c_k with sum c_k=0, dual b with <b_j,c_k>
    if kind=="L":
        dim=2*nu; cs=[]; ds=[]
        for k in range(nu):
            c=[0]*dim; c[2*k]=1; d=[0]*dim; d[2*k+1]=1; cs.append(c); ds.append(d)
        return cs,ds,dim,nu
    r=nu-1; dim=2*r; cs=[]; ds=[]        # c_1..c_r basis, c_nu=-sum; b_j dual
    for k in range(r):
        c=[0]*dim; c[k]=1; d=[0]*dim; d[r+k]=1; cs.append(c); ds.append(d)
    cs.append([-1]*r+[0]*r); ds.append([0]*r+[-1]*r)
    return cs,ds,dim,r
for kind,nu in (("K",2),("L",2),("K",4)):
    cs,ds,dim,delta=model(kind,nu)
    st=[stalk(cs,ds,dim-m,dim,m) for m in range(delta)]
    print("2. Q_%s, nu=%d (genus %d), delta=%d: stalks H^m(IC(Lambda^{top-m})), m=0..delta-1:"%(kind,nu,nu//2+1,delta),st,"; 1+sum =",1+sum(st),"; components:",nu if kind=="K" else 2)
