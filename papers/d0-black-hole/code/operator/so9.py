# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Real symmetric 16x16 gamma matrices of SO(9), and the 11d gamma matrices built on them (light-cone split).
import numpy as np, itertools
def gammas9():
    s1=np.array([[0,1],[1,0.]]);s3=np.diag([1.,-1]);e=np.array([[0,1],[-1,0.]]);I=np.eye(2)
    def k(*a):
        M=np.eye(1)
        for x in a: M=np.kron(M,x)
        return M
    # 7 real antisymmetric 8x8 matrices with {l_a,l_b}=-2 delta
    l=[k(e,I,s1),k(e,I,s3),k(s1,e,I),k(s3,e,I),k(I,s1,e),k(I,s3,e),k(e,e,e)]
    g=[np.kron(e,x) for x in l]+[np.kron(s1,np.eye(8)),np.kron(s3,np.eye(8))]
    return np.array(g)
g=gammas9()
for a in range(9):
    for b in range(9): assert np.allclose(g[a]@g[b]+g[b]@g[a],2*(a==b)*np.eye(16))
    assert np.allclose(g[a],g[a].T)
g2=np.zeros((9,9,16,16))
for a,b in itertools.permutations(range(9),2): g2[a,b]=g[a]@g[b]
g3=np.zeros((9,9,9,16,16))
for a,b,c in itertools.permutations(range(9),3): g3[a,b,c]=g[a]@g[b]@g[c]
g4=np.zeros((9,9,9,9,16,16))
for p in itertools.permutations(range(9),4): g4[p]=g[p[0]]@g[p[1]]@g[p[2]]@g[p[3]]
def asym3(x): return (x+np.moveaxis(x,(0,1,2),(1,2,0))+np.moveaxis(x,(0,1,2),(2,0,1))-np.moveaxis(x,(0,1,2),(1,0,2))-np.moveaxis(x,(0,1,2),(0,2,1))-np.moveaxis(x,(0,1,2),(2,1,0)))/6
