# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""Linearisation at a slice.  F = e^t y(t,theta); equation psi(y+y_t, y_a, y_b, .) = 0.  Perturbation F -> F + e^{lam t} d(theta):
   (lam M1 + M0) d = 0 , M1 d = psi(d,y_a,y_b,.) , M0 d = psi(y+y_t,d_a,y_b,.) + psi(y+y_t,y_a,d_b,.),
restricted to normal fields; rate operator A = -M1^+ M0 (weighted least squares)."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
from base import *
def slice_ops(bs,y,yt=None):
    """y, yt: coefficient vectors.  Returns matrices M1, M0 (rows weighted), G (tangential part, 3 N rows), tangent frames."""
    Y,Ya,Yb=bs.B0@y,bs.Ba@y,bs.Bb@y; X=Y+(bs.B0@yt if yt is not None else 0)
    area=np.sqrt((E3(X,Ya,Yb)**2).sum(1)+phi3(X,Ya,Yb)**2); W=np.sqrt(bs.wq/np.maximum(area,1e-12))[:,None,None]
    M1=(W*(S3(Ya,Yb)@bs.B0)).reshape(-1,bs.d)
    M0=(W*(S3(Yb,X)@bs.Ba+S3(X,Ya)@bs.Bb)).reshape(-1,bs.d)
    T=np.stack([X,Ya,Yb],1); Q=np.linalg.qr(np.swapaxes(T,1,2))[0]                # (N,7,3)
    G=(np.sqrt(bs.wq)[:,None,None]*(np.swapaxes(Q,1,2)@bs.B0)).reshape(-1,bs.d)/s3
    return M1,M0,G,area
def normal_space(G):
    e,V=np.linalg.eigh(G.T@G); k=int((e<.5).sum()); return V[:,:k],e
def rate_operator(bs,y,yt=None):
    M1,M0,G,area=slice_ops(bs,y,yt); BN,e=normal_space(G)
    A=-np.linalg.lstsq(M1@BN,M0@BN,rcond=None)[0]; return A,BN,e
def rates(A):
    ev,V=np.linalg.eig(A); o=np.argsort(ev.real); return ev[o],V[:,o]
def psi_mode(bs,yn,lam0=.5697):
    """bounded symmetric solution r^lam psi(theta) of the linear equation on R^3 (fields with z = h = 0): least singular value of lam M1 + M0"""
    M1,M0,G,area=slice_ops(bs,yn)
    # subspace z = h = 0
    Zv=np.zeros((bs.N,3,7)); Zv[:,0,[0,2,4]]=1/s3; Zv[:,1,[1,3,5]]=1/s3; Zv[:,2,6]=1
    C=(np.sqrt(bs.wq)[:,None,None]*(Zv@bs.B0)).reshape(-1,bs.d); u,s,vt=np.linalg.svd(C,full_matrices=True); r=int((s>1e-8).sum()); U=vt[r:].T
    A1,A0=M1@U,M0@U; H=[A0.T@A0,A0.T@A1+A1.T@A0,A1.T@A1,A1.T@A1]
    return U,A1,A0
def ls_rate(A1,A0,lam):
    """minimise |(lam A1 + A0)x|/|A1 x| over x and lam near a start value"""
    N=A1.T@A1; c=np.linalg.cholesky(N+1e-14*np.trace(N)*np.eye(len(N)))
    for _ in range(30):
        R=lam*A1+A0; H=np.linalg.solve(c,np.linalg.solve(c,R.T@R).T); e,V=np.linalg.eigh((H+H.T)/2); x=np.linalg.solve(c.T,V[:,0])
        new=-(A1@x)@(A0@x)/((A1@x)@(A1@x))
        if abs(new-lam)<1e-13: break
        lam=new
    return lam,x,np.sqrt(abs(e[0]))
if __name__=="__main__":
    for K in (6,9,12):
        bs=Basis(K,3*int(np.ceil(K*1.2*2.5/3)))
        y=bs.fit(cone(bs.pa,bs.pb))[0]; A,BN,e=rate_operator(bs,y); ev,_=rates(A)
        print(f"K={K} dim {bs.d} pts {bs.N} normal fields {BN.shape[1]}  gap in tangential part: {e[e<.5].max():.1e} {e[e>.5].min():.3f}")
        print("   cone: rates <1:",int((ev.real<1).sum())," >1:",int((ev.real>1).sum()),"  near:",np.round(ev[abs(ev-0.5)<5.2],4))
        z,h=cover(bs.pa,bs.pb,1,0); n,r=bs.fit(from_zvwh(z,0*z,0*z,h)); U,A1,A0=psi_mode(bs,n)
        print("   fit of the cover:",f"{r:.1e}")
        for s in (.57,2.3,-2.57,-4.3,1.3,-.5,3.,-3.5):
            lam,x,sv=ls_rate(A1,A0,s); print(f"   outer linear rate from {s}: {lam:.6f}  residual {sv:.1e}")
