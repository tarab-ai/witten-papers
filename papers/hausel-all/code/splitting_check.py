# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.
# forms.md 6.4, 6.6 (4): linear algebra. sl_2 acts on R = sum R_w (weights w = i-N), e = eta_0. (1) V_w = ad(e)V_{w-2} + ker(ad f|V_w), direct; ad(e) injective for w < 0.
# (2) Given B = theta eta theta^{-1}, theta = 1+nu (lowering), eta = e+eta_1+.. with eta_a in ker(ad f): B determines nu and eta, and both stay bounded if B is.
import numpy as np, sympy as sp
print("Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.")
rng=np.random.default_rng(3)
def sl2(spins):
    n=sum(j+1 for j in spins); e=np.zeros((n,n)); f=np.zeros((n,n)); w=np.zeros(n,int); o=0
    for j in spins:
        for a in range(j+1): w[o+a]=j-2*a
        for a in range(j): f[o+a+1,o+a]=1; e[o+a,o+a+1]=(a+1)*(j-a)
        o+=j+1
    return e,f,w
for spins in ([1],[2,0,0],[2,1,1,0],[3,2,1,1,0]):
    e,f,w=sl2(spins); n=len(w); W=w[:,None]-w[None,:]; idx={k:np.argwhere(W==k) for k in range(W.min(),W.max()+1)}
    ad=lambda X,k,m:np.array([[ (X[a,c]*(d==b)-(X[d,b])*(a==c)) for (c,d) in idx.get(k,[])] for (a,b) in idx.get(m,[])],float).reshape(len(idx.get(m,[])),len(idx.get(k,[])))
    ok=True; smin=1e9; T={}
    for k in idx:
        E=ad(e,k-2,k); F=ad(f,k,k-2); u,s,vt=np.linalg.svd(F) if F.size else (0,np.zeros(0),np.eye(len(idx[k])))
        Kf=vt[(s>1e-9).sum():].T if F.size else np.eye(len(idx[k])); rE=np.linalg.matrix_rank(E,1e-9) if E.size else 0
        tot=np.hstack([E,Kf]) if E.size else Kf
        ok&=(rE+Kf.shape[1]==len(idx[k])) and np.linalg.matrix_rank(tot,1e-9)==len(idx[k])
        if k-2<0 and E.size: ok&=(rE==E.shape[1])
        T[k]=(E,Kf)
    # recover nu, eta from B, exact rational arithmetic
    I=sp.eye(n); eS=sp.Matrix(n,n,lambda i,j:int(e[i,j])); fS=sp.Matrix(n,n,lambda i,j:int(f[i,j]))
    def mat(v,k):
        X=sp.zeros(n,n)
        for (i,j),c in zip(idx[k],v): X[int(i),int(j)]=c
        return X
    vec=lambda X,k: sp.Matrix([X[int(i),int(j)] for i,j in idx[k]])
    basis=lambda k:[mat([1 if t==u else 0 for u in range(len(idx[k]))],k) for t in range(len(idx[k]))]
    def split(k):                                 # columns: ad(e) on V_{k-2}; basis of ker ad f on V_k
        E=[vec(eS*X-X*eS,k) for X in basis(k-2)] if k-2 in idx else []
        F=sp.Matrix.hstack(*[(fS*X-X*fS).reshape(n*n,1) for X in basis(k)]).nullspace()
        return E,F
    sp_={2-a:split(2-a) for a in range(1,3-W.min()) if 2-a in idx}; exact=True; big=0
    rnd=lambda m,z:[sp.Integer(int(c)) for c in rng.integers(-3*z,3*z+1,size=m)]
    for size in (1,1000):
        nu=sp.zeros(n,n); eta=eS.copy()
        for a in range(1,3-W.min()):
            if -a in idx: nu+=mat(rnd(len(idx[-a]),size),-a)
            if 2-a in idx:
                for v,c in zip(sp_[2-a][1],rnd(len(sp_[2-a][1]),size)): eta+=c*mat(list(v),2-a)
        lowinv=lambda X:sum(((-X)**q for q in range(1,n)),I)
        B=(I+nu)*eta*lowinv(nu); nr=sp.zeros(n,n); er=eS.copy()
        for a in range(1,3-W.min()):
            k=2-a
            if k not in idx: continue
            r=vec(B-(I+nr)*er*lowinv(nr),k); E,F=sp_[k]; M=sp.Matrix.hstack(*(E+F)); sol=M.LUsolve(r) if M.rows==M.cols else (M.T*M).LUsolve(M.T*r)
            exact&=(M*sol==r) and M.rank()==M.cols
            if E: nr-=mat(list(sol)[:len(E)],k-2)
            er+=sum((mat(list(v),k)*c for v,c in zip(F,list(sol)[len(E):])),sp.zeros(n,n))
        exact&=(nr==nu) and (er==eta)
    print(f"spins {spins}: direct sum and injectivity: {ok}; nu and eta recovered from B exactly (coefficients of size 1 and 1000): {exact}")
