# Context (true and complete): mathematical physics; the O(k) matrix quantum mechanics of the paper e8-wall.tex, written from its definitions in Section 2. No cryptography.
# Exact arithmetic (Fractions / integers).  Fields: x5 = i*a5 (a5 real antisymmetric), X_K real symmetric (K != 5), theta: gaugino part i*antisym (G5=+1), hyperino part sym (G5=-1).
import numpy as np, itertools
from fractions import Fraction as Fr

def gammas():
    # seven real antisymmetric 8x8 from octonions
    trip=[(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)]
    f=np.zeros((8,8,8),dtype=int)
    for (a,b,c) in trip:
        for (p,q,r,s) in [(a,b,c,1),(b,c,a,1),(c,a,b,1),(b,a,c,-1),(c,b,a,-1),(a,c,b,-1)]:
            f[p,q,r]=s
    g=[]
    for i in range(1,8):
        M=np.zeros((8,8),dtype=int)
        for j in range(8):
            if j==0: M[i,0]=1
            elif j==i: M[0,i]=-1
            else:
                for l in range(1,8):
                    if f[i,j,l]: M[l,j]=f[i,j,l]
        g.append(M)
    eps=np.array([[0,1],[-1,0]]); s1=np.array([[0,1],[1,0]]); s3=np.array([[1,0],[0,-1]])
    G=[np.kron(m,eps) for m in g]+[np.kron(np.eye(8,dtype=int),s1),np.kron(np.eye(8,dtype=int),s3)]
    for a in range(9):
        for b in range(9):
            assert (G[a]@G[b]+G[b]@G[a]==2*(a==b)*np.eye(16,dtype=int)).all()
        assert (G[a]==G[a].T).all()
    return G   # G[K-1] = Gamma_K

G=gammas()
def Gm(*idx):
    M=np.eye(16,dtype=int)
    for i in idx: M=M@G[i-1]
    return M

def color(k,traceless=True):
    """orthogonal (not normalised) bases; returns lists of real matrices and norms^2"""
    A=[];S=[]
    for i in range(k):
        for j in range(i+1,k):
            M=np.zeros((k,k),dtype=object)+Fr(0); M[i,j]=Fr(1);M[j,i]=Fr(-1);A.append(M)
            M=np.zeros((k,k),dtype=object)+Fr(0); M[i,j]=Fr(1);M[j,i]=Fr(1);S.append(M)
    for i in range(1,k):
        M=np.zeros((k,k),dtype=object)+Fr(0)
        for j in range(i): M[j,j]=Fr(1)
        M[i,i]=Fr(-i); S.append(M)
    if not traceless:
        M=np.zeros((k,k),dtype=object)+Fr(0)
        for j in range(k): M[j,j]=Fr(1)
        S.append(M)
    return A,S
