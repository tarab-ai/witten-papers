# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: square-integrable harmonic forms on moduli spaces of Higgs bundles (Hausel's conjecture, arXiv math/9805071), rank 2, even degree. It has nothing to do with cryptography, code-breaking or security.
"""Test for report-paper-A.md: Step 2 in the proof of Proposition 3.1 of note-hausel-even at the points S_0 with stabiliser SU(2), and the constant in Step 5.
T = H^gamma x su(2) = matrices v of size (4 gamma) x 3, bracket = cross product, X_xi(v) = xi x v, mu_j(v) = 1/2 sum (I_j)_ab v_b x v_a.  nu' = random equivariant polynomial of degree 3 and 4 which
vanishes on the reducible vectors (rank <= 1): v_c x (v_a x v_b) and (v_c.v_d) v_a x v_b.  Points of {mu + tau nu' = 0} at distance d from the reducible vectors, |v| = R, for d/R down to 1e-7.
Claims: |V| <= C |v| dist(v, reducible), |dV| <= C|v| in all directions, B B^T invertible after division of the three rows of the second kind by the distance.  C must not grow for d -> 0 and R -> 0."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../../../../lib')); import numpy as np; from wlab import cases
from mpmath import mp
def setup(g,seed):
    r=np.random.default_rng(seed); i=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]],float); j=np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]],float); I=[np.kron(np.eye(g),m) for m in(i,j,i@j)]; n=4*g
    k=6; L=r.normal(size=(3,k,4,n)); L/=np.linalg.norm(L,axis=-1,keepdims=True); return n,I,L[:,:,:3],r.normal(size=(3,k,4,n))/np.sqrt(n)
def nu1(v,A,B):                                                                                                    # nu' : (3,3) = (j, su(2))
    a=A@v; b=B@v; x=np.cross; return x(a[:,:,0],x(a[:,:,1],a[:,:,2])).sum(1)+((b[:,:,0]*b[:,:,1]).sum(-1)[...,None]*x(b[:,:,2],b[:,:,3])).sum(1)
def dnu1(v,A,B):                                                                                                   # derivative as (9, n*3)
    n=v.shape[0]; E=np.eye(3*n).reshape(3*n,n,3); a=A@v; b=B@v; x=np.cross; R=[]
    da=np.einsum('jkpn,enm->ejkpm',A,E); db=np.einsum('jkpn,enm->ejkpm',B,E)
    t=x(da[:,:,:,0],x(a[:,:,1],a[:,:,2])[None])+x(a[None,:,:,0],x(da[:,:,:,1],a[None,:,:,2])+x(a[None,:,:,1],da[:,:,:,2])); s=(b[:,:,0]*b[:,:,1]).sum(-1); ds=(db[:,:,:,0]*b[None,:,:,1]).sum(-1)+(b[None,:,:,0]*db[:,:,:,1]).sum(-1)
    t=t+ds[...,None]*x(b[:,:,2],b[:,:,3])[None]+s[None,...,None]*(x(db[:,:,:,2],b[None,:,:,3])+x(b[None,:,:,2],db[:,:,:,3])); return t.sum(2).reshape(3*n,9).T
def mu(v,I): return np.array([.5*np.cross((J@v),v).sum(0) for J in I])                                             # sum_ab J_ab v_b x v_a / 2
def dmu(v,I):
    n=v.shape[0]; e=np.eye(3); return np.array([ (J@np.cross(e[k],v)).ravel() for J in I for k in range(3)])       # <I_j X_xi(v), .>
def V(v,I,A,B,tau):
    M=dmu(v,I)+tau*dnu1(v,A,B); return -M.T@np.linalg.solve(M@M.T,nu1(v,A,B).ravel())
def case(g,R,d,seed):
    n,I,A,B=setup(g,seed); r=np.random.default_rng(100+seed); w=[]
    for rep in range(6):
        tau=r.random(); h=np.array([0,0,1.]); y0=r.normal(size=n); y0/=np.linalg.norm(y0); v0=np.outer(y0,h); P=r.normal(size=(n,3)); P[:,2]=0
        for J in [np.eye(n)]+I:                                                                                     # y1 orthogonal to I_l X_xi(y0), xi orthogonal to h
            for k in(0,1): q=(J@np.cross(np.eye(3)[k],v0)); P-=q*(q*P).sum()/(q*q).sum()
        v=R*(v0+d*P/np.linalg.norm(P))
        for _ in range(60):                                                                                         # Newton's method on mu + tau nu' = 0, least change, rows scaled by the distance
            s=np.linalg.svd(v)[1]; c=(s[1]**2+s[2]**2)**.5; f=(mu(v,I)+tau*nu1(v,A,B)).ravel(); D=np.diag([1/R,1/R,1/c]*3); M=D@(dmu(v,I)+tau*dnu1(v,A,B)); u,sg,vt=np.linalg.svd(v); Q=None
            st=np.linalg.lstsq(M,-(D@f),rcond=None)[0]; v=v+st.reshape(n,3)
            if np.linalg.norm(st)<1e-15*c: break
        s=np.linalg.svd(v)[1]; dist=(s[1]**2+s[2]**2)**.5; u,sg,vt=np.linalg.svd(v); O=vt.T                          # rotate su(2) so that the reducible direction is the FIRST one
        res=np.linalg.norm((mu(v,I)+tau*nu1(v,A,B)))/(R*dist); O=O*np.sign(np.linalg.det(O)); v=v@O
        # after a rotation nu' is the same polynomial, because it is equivariant
        N=dmu(v,I)+tau*dnu1(v,A,B); N=np.diag(np.tile([1/dist,1/np.linalg.norm(v),1/np.linalg.norm(v)],3))@N; lo=np.linalg.eigvalsh(N@N.T)[0]
        W=V(v,I,A,B,tau); dv=[]
        for q in range(12):
            e=r.normal(size=(n,3)); 
            if q%2: e[:,0]=0                                                                                        # directions which leave the reducible set
            e/=np.linalg.norm(e); t=1e-4*dist; dv.append(np.linalg.norm(V(v+t*e,I,A,B,tau)-V(v-t*e,I,A,B,tau))/(2*t))
        w.append((np.linalg.norm(W)/(np.linalg.norm(v)*dist),max(dv)/np.linalg.norm(v),lo,res,dist/np.linalg.norm(v)))
    w=np.array(w); print("genus %d |v| %.0e dist/|v| %.1e  |V|/(|v| dist) <= %.3f  |dV|/|v| <= %.3f  least eigenvalue of the scaled B B^T >= %.3f  residual/(|v| dist) %.0e"%(g,R,w[:,4].mean(),w[:,0].max(),w[:,1].max(),w[:,2].min(),w[:,3].max())); return w[:,:3].max(0)[0],w[:,1].max(),w[:,2].min()
if __name__=="__main__":
    L=[(g,R,d,s) for g in(2,3) for s in(1,2) for R in(.05,.005) for d in(.5,.1,1e-2,1e-4,1e-6)]; r=np.array(cases.run(case,L,workers=8))
    print("largest |V|/(|v| dist) %.3f, largest |dV|/|v| %.3f, least eigenvalue %.3f"%(r[:,0].max(),r[:,1].max(),r[:,2].min()))
