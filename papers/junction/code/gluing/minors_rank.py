# Context (true and complete): mathematics, calibrated geometry (Cayley four-folds in flat eight-space, junctions of domain walls, hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""FLOATING POINT TEST, no part of a proof.  Section 8 of note-junction/junction.tex, after (8.1): at a Cayley plane xi = graph of G over the (z,s)-plane xi_0 let U(xi) be the
3-space of the forms A.Phi whose derivative at xi vanishes.  Claim: |det(U(xi) -> U(xi_0))| = |1 - det G| / (det(1 + G^T G))^(1/2)."""
import numpy as np, itertools
from scipy.linalg import expm
# coordinates (Re z, Im z, Re s, Im s, Re v, Im v, Re w, Im w)
Z=[np.eye(8)[2*k]+1j*np.eye(8)[2*k+1] for k in range(4)]; z,s,v,w=Z; perms=[(p,np.linalg.det(np.eye(4)[list(p)])) for p in itertools.permutations(range(4))]
def wedge(*f):
    T=np.einsum('a,b,c,d->abcd',*f); return sum(e*np.transpose(T,p) for p,e in perms)
kap=[(a.real,a.imag) for a in Z]; Phi=sum(wedge(*kap[i],*kap[j]) for i in range(4) for j in range(i)).real+wedge(z,v,w,s).real
gens=[]; pairs=list(itertools.combinations(range(8),2))
for i,j in pairs:
    A=np.zeros((8,8)); A[i,j]=1; A[j,i]=-1; gens.append(sum(np.moveaxis(np.tensordot(A,Phi,axes=(1,k)),0,k) for k in range(4)).ravel())
u,sv,vt=np.linalg.svd(np.array(gens),full_matrices=True); print('dimension of the span of A.Phi:',(sv>1e-9).sum()); tau=vt[:7].reshape(7,8,8,8,8); stab=u[:,7:].T
def U(E):                                                    # E (8,4) orthonormal: left null space of the derivative
    D=[]
    for t in tau:
        r=[]
        for i in range(4):
            T=t
            for k in range(3,-1,-1): T=np.tensordot(T,E[:,k],axes=(k,0)) if k!=i else T
            r.append(T)
        D.append(np.concatenate(r))
    a,b,c=np.linalg.svd(np.array(D)); return a[:,4:],b
E0=np.eye(8)[:,:4]; U0,b0=U(E0); print('singular values at xi_0:',np.round(b0,6)); rng=np.random.default_rng(1); worst=0.
for _ in range(200):
    A=np.zeros((8,8))
    for y in stab*rng.normal(size=(len(stab),1))*.4:
        for (i,j),q in zip(pairs,y): A[i,j]+=q; A[j,i]-=q
    E=expm(A)[:,:4]; val=np.einsum('abcd,a,b,c,d',Phi,*E.T); X,b=U(E); G=E[4:]@np.linalg.inv(E[:4]); d=abs(np.linalg.det(X.T@U0)); f=abs(1-np.linalg.det(G))/np.sqrt(np.linalg.det(np.eye(4)+G.T@G)); worst=max(worst,abs(d-f),abs(val-1),b[4:].max())
print('200 random Cayley planes: largest deviation from the formula (and from Phi = 1, rank 4) %.1e'%worst)
