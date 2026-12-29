# Context (true and complete): mathematics, homological algebra of a two-dimensional supersymmetric field theory
# (Gaiotto-Moore-Witten, arXiv:1506.04087, Section 7.10.1). Nothing here concerns cryptography, security or code-breaking.
"""Theory T^N (all R_ij = Z): the matrix E of the rotation interface, (D.1) with R = 1, against the class of tau^{-1} = S^{-1}[1],
S the Serre functor of the thimble category, computed from the Euler form of the Hop complexes (5.83)-(5.86) with all A = Z."""
import numpy as np
def chi(N):
    X=np.eye(N,dtype=int); low=lambda v:2*v<N
    for i in range(N):
        for j in range(N):
            if i==j: continue
            if low(i) and low(j): X[i,j]=-1 if j==i+1 else 0
            elif low(j): X[i,j]=1 if j==N-i else 0          # degree j-k = 0
            elif low(i): X[i,j]=-1 if i==N-j-1 else 0       # degree k-i = 1
    return X
def E(N):
    M=np.zeros((N,N),int); M[0,0]-=1; M[0,N-1]-=1
    for j in range(N-1): M[j+1,j]+=1
    for j in range(1,N):
        if 2*j<N-1: M[N-j,j]+=1
    for j in range(0,N):
        if 2*j<N-2: M[N-1-j,j]+=1
    return M
res={}
for N in range(2,41):
    X=chi(N); Xi=np.rint(np.linalg.inv(X)).astype(int); assert (X@Xi==np.eye(N,dtype=int)).all()
    e=E(N); I=np.eye(N,dtype=int)
    # Hom(a,b)=a^T X b, Hom(a,b)=Hom(b,Sa) => S = X^{-1} X^T ; tau^{-1} = -S^{-1}
    ti=-(np.rint(np.linalg.inv(X.T)).astype(int)@X)
    r=dict(periodic=(np.linalg.matrix_power(e,N+1)==I).all(), tau_inv_rows=(e.T==ti).all(), tau_inv_cols=(e==ti).all(),
           isometry=(e@X@e.T==X).all(), tau_periodic=(np.linalg.matrix_power(ti,N+1)==I).all(), T1_to_T0=(N<3 or (ti[:,1]==I[:,0]).all()))
    for a,b in r.items(): res.setdefault(a,[]).append(bool(b))
for a,b in res.items(): print(a, "all N=2..40" if all(b) else f"fails at N={[n+2 for n,x in enumerate(b) if not x][:8]}")
