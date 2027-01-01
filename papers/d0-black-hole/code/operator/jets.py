# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Random 2-jets (R, DR, DDR) of the curvature of a Ricci-flat metric in d Euclidean dimensions, by linear algebra.
# Convention: [D_m,D_n]V_a = R_{abmn} V_b  (R_{mnab} acts on the index pair ab).
import numpy as np, itertools, scipy.sparse as sp, scipy.sparse.linalg as sl
ein=lambda *a:np.einsum(*a,optimize=True)
def weyl_basis(d,lc=False):   # lc: index 0 is '+', which is never contracted (lower '-' components vanish)
    P=list(itertools.combinations(range(d),2)); N=d**4; rows=[]
    ix=lambda *a:np.ravel_multi_index(a,(d,)*4)
    B=[]   # basis of symmetric pair tensors
    for u in range(len(P)):
        for v in range(u,len(P)):
            T=np.zeros((d,)*4)
            for (a,b),(c,e) in {(P[u],P[v]),(P[v],P[u])}:
                T[a,b,c,e]=T[b,a,e,c]=1;T[b,a,c,e]=T[a,b,e,c]=-1
            B.append(T.ravel())
    B=np.array(B); T=B.reshape((-1,)+(d,)*4)
    C=np.concatenate([(T+T.transpose(0,1,3,4,2)+T.transpose(0,1,4,2,3)).reshape(len(B),-1),ein('zabcb->zac',T[...,1:,:,1:] if lc else T).reshape(len(B),-1)],1)
    u,s,vt=np.linalg.svd(C.T@np.eye(len(C)) if False else C.T,full_matrices=True)
    r=(s>1e-9*s[0]).sum(); W=vt[r:]@B; q,_=np.linalg.qr(W.T); return q.T.reshape((-1,)+(d,)*4)
def curvact(R,X,lc=False):    # [D_m,D_n] X_{a1..ak} -> array [m,n,a1..ak]
    k=X.ndim; out=0; s0=1 if lc else 0
    for i in range(k):
        y=np.tensordot(R[...,s0:],np.take(X,range(s0,X.shape[i]),axis=i),axes=([3],[i]))   # R[m,n,a,b] X[..b..] -> m,n,a,rest
        out=out+np.moveaxis(y,2,2+i)
    return out
def jets(d,rng,lc=False):
    W=weyl_basis(d,lc); w=len(W); R=ein('z,zabcd->abcd',rng.normal(size=w),W)
    # DR = x[m,z] W_z with Bianchi D_[m R_ab]cd=0
    def bianchi(lead):   # matrix for unknown x[m,z] -> cyc
        T=W
        A=np.zeros((d*w,d**5))
        for m in range(d):
            X=np.zeros((w,d,)+(d,)*4); X[:,m]=T; A[m*w:(m+1)*w]=(X+X.transpose(0,2,3,1,4,5)+X.transpose(0,3,1,2,4,5)).reshape(w,-1)
        return A
    A=bianchi(0); G=A@A.T; ev,U=np.linalg.eigh(G); K=U[:,ev<1e-9*ev[-1]]; n1=K.shape[1]
    DR1=ein('kmz,zabcd->kmabcd',K.T.reshape(n1,d,w),W)                # basis of DR
    DR=ein('k,kmabcd->mabcd',rng.normal(size=n1),DR1)
    # DDR[m,n,abcd]=y[m,k] DR1_k[n,abcd]; condition: antisymmetric part in mn = curvature action
    target=curvact(R,R,lc)
    M=np.zeros((d*n1,d*d*w)); proj=ein('kmabcd,zabcd->kmz',DR1,W)     # coordinates in the Weyl basis
    for m in range(d):
        X=np.zeros((n1,d,d,w)); X[:,m]=proj; M[m*n1:(m+1)*n1]=(X-X.transpose(0,2,1,3)).reshape(n1,-1)
    b=ein('mnabcd,zabcd->mnz',target,W).ravel()
    y,res,rk,_=np.linalg.lstsq(M.T,b,rcond=1e-10)
    # add a random homogeneous solution
    z=rng.normal(size=d*n1); z=z-np.linalg.lstsq(M.T,M.T@z,rcond=1e-10)[0]
    DDR=ein('mk,knabcd->mnabcd',(y+z).reshape(d,n1),DR1)
    err=np.abs(DDR-DDR.swapaxes(0,1)-target).max()
    return R,DR,DDR,err
if __name__=='__main__':
    for d,lc in ((4,False),(5,False),(5,True)):
        R,DR,DDR,err=jets(d,np.random.default_rng(1),lc); print('d =',d,'light-cone' if lc else '',' error of [D,D]R = R.R :',err,' sizes',np.abs(R).max(),np.abs(DR).max(),np.abs(DDR).max())
