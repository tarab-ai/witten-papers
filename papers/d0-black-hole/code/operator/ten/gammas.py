# Context (true and complete): pure mathematics and mathematical physics.
# Real 32x32 gamma matrices of 11 dimensions. Directions 0=t(-),1=r(+),2=y(-),3=s(+), null pairs (4,5),(6,7),(8,9) with eta_45=1, 10=w(+).
import numpy as np, itertools
e2=np.eye(2); sx=np.array([[0,1.],[1,0]]); ep=np.array([[0,1.],[-1,0]]); sz=np.diag([1.,-1]); kr=np.kron
def make():
    up=np.array([[0,1.],[0,0]]); dn=up.T; r2=2**.5
    # four unpaired: signature (2,2), real 4x4: t: ep x 1... choose anticommuting set
    u=[kr(ep,e2),kr(sx,e2),kr(sz,ep),kr(sz,sx)]; u5=u[0]@u[1]@u[2]@u[3]        # squares -1,+1,-1,+1 ; u5^2=1
    G=[kr(kr(kr(x,sz),sz),sz) for x in u]; G=[kr(kr(kr(x,e2),e2),e2) for x in u]; 
    def pair(i,m): 
        f=[sz if j<i else (m if j==i else e2) for j in range(3)]; return kr(kr(kr(u5,f[0]),f[1]),f[2])
    for i in range(3): G+= [r2*pair(i,up),r2*pair(i,dn)]
    Gw=kr(kr(kr(u5,sz),sz),sz); G.append(Gw); return np.array(G)
G=make(); eta=np.zeros((11,11))
for a in range(11):
    for b in range(11): x=(G[a]@G[b]+G[b]@G[a])/2; eta[a,b]=x[0,0]; assert np.abs(x-eta[a,b]*np.eye(32)).max()<1e-14
ieta=np.linalg.inv(eta)
def conj():                     # C Gamma_a = -Gamma_a^T C
    M=np.concatenate([np.kron(np.eye(32),g.T).reshape(32*32,-1)+np.kron(g.T,np.eye(32)) for g in G]); M=np.concatenate([np.kron(np.eye(32),g.T)+np.kron(g.T,np.eye(32)) for g in G])
    # (C G + G^T C)_{ij}: vec row-major: C_{ik}G_{kj} + G_{ki}C_{kj}
    M=np.concatenate([np.einsum('ip,qj->ijpq',np.eye(32),g).reshape(1024,1024)+np.einsum('pi,qj->ijpq',g,np.eye(32)).reshape(1024,1024) for g in G[:11]]); w,v=np.linalg.eigh(M.T@M); assert w[0]<1e-10 and w[1]>1e-3
    C=v[:,0].reshape(32,32); return C/np.abs(C).max()
C=conj(); assert np.abs(C+C.T).max()<1e-12 and all(np.abs(C@g-(C@g).T).max()<1e-12 for g in G)
def asym(n):                    # antisymmetrised products with ordered lower indices -> dict tuple -> matrix
    o={}
    for t in itertools.combinations(range(11),n):
        s=0
        for p in itertools.permutations(range(n)):
            m=np.eye(32)
            for i in p: m=m@G[t[i]]
            s=s+round(np.linalg.det(np.eye(n)[list(p)]))*m
        o[t]=s/np.prod(range(1,n+1))
    return o
if __name__=='__main__':
    print('eta diag',np.diag(eta),'pairs',eta[4,5],eta[6,7],eta[8,9]); P=np.eye(32)
    print('chirality blocks: Gamma_w diagonal, trace %g; C couples opposite chirality: %s'%(np.trace(G[10]),np.abs((np.eye(32)+G[10])@C@(np.eye(32)+G[10]).T).max()<1e-12 or 'no'))
    print('number of nonzero entries of Gamma_a:',[int((np.abs(g)>0).sum()) for g in G])
