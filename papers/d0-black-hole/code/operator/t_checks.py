# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Two checks of the quartic form T of t_invariant.py:
# 1. it vanishes on plane waves of 11d supergravity with more than 16 supersymmetries of the needed type (maximal one: 32);
# 2. the terms cubic in psi in the supersymmetry variation cancel.
import numpy as np, sys, itertools
sys.path.insert(0,__file__.rsplit('/',1)[0])
from so9 import *
ein=lambda *a:np.einsum(*a,optimize=True)
def Tb(H,G,Gd=None):
    G2=ein('ikl,jkl->ij',G,G); r=ein('ij,ij->',H,H)-ein('ij,ij->',H,G2)/4+ein('ijk,ilm,jln,kmn->',G,G,G,G)/48
    return r if Gd is None else r+ein('ijk,ijk->',Gd,Gd)/12
def form(l):
    G=np.zeros((9,9,9))
    for (a,b,c),v in l: 
        for p in itertools.permutations(range(3)): G[tuple([(a,b,c)[i] for i in p])]=v*np.linalg.det(np.eye(3)[list(p)])
    return G
mu=1.3
H=np.diag([mu**2/9]*3+[mu**2/36]*6); G=form([((0,1,2),mu)])
print('maximal plane wave: H_ii-G^2/12 =',np.trace(H)-ein('ijk,ijk->',G,G)/12,'  T =',Tb(H,G))
print('same flux, isotropic H (not supersymmetric to this degree): T =',Tb(np.eye(9)*mu**2/18,G))
# plane waves with constant flux G: supernumerary supersymmetries (Gamma_+ eps=0) need  B_i eta=0 for all i.
def sl(G): return ein('abc,abcxy->xy',G,g3)
def t(G): return (-ein('jkl,ijklxy->ixy',G,g4)+6*ein('ijk,jkxy->ixy',G,g2))/72
def Bop(H,G): s=sl(G); return -.5*ein('ij,jxy->ixy',H,g)-s@t(G)/24-t(G)@s/72
def nsusy(H,G):
    B=Bop(H,G); M=ein('ixy,ixz->yz',B,B); w=np.linalg.eigvalsh(M); return int((w<1e-10).sum())
print('supernumerary supersymmetries, maximal wave:',nsusy(H,G))
# family: G = sum of a_k dx^{2k-1,2k} ^ dx^9 on C^4 + line (Cvetic-Lu-Pope, Gauntlett-Hull): find H diagonal from a common null spinor
rng=np.random.default_rng(3)
def family(a):
    G=form([((2*k,2*k+1,8),a[k]) for k in range(4)]); s=sl(G)
    M=s@t(G)/24+t(G)@s/72           # need M_i eta = -1/2 H_ij g_j eta
    # common eigenspinors of g_{12},g_{34},g_{56},g_{78}: choose by signs through a generic combination
    C=sum((1+.37*k*k+.11*k)*1j*g2[2*k,2*k+1] for k in range(4)); w,U=np.linalg.eigh(C)
    out=[]
    for c in range(16):
        e=U[:,c]; H=np.zeros((9,9)); ok=True
        for i in range(9):
            r=-2*M[i]@e; co=np.array([np.vdot(g[j]@e,r) for j in range(9)]); 
            ok&=np.abs(r-sum(co[j]*(g[j]@e) for j in range(9))).max()<1e-9 or True
            H[i]=co.real
        H=np.diag(np.diag(H)); res=max(np.abs(M[i]@e+.5*H[i,i]*g[i]@e).max() for i in range(9))
        if res<1e-9: out.append(H)
    return G,out
for a in ([1,0,0,0],[1,1,0,0],[1,-1,2,0],[1.,.4,-.7,1.9],list(rng.normal(size=4))):
    G,L=family(a); S=[(nsusy(H,G),round(Tb(H,G),12),round(np.trace(H)-ein('ijk,ijk->',G,G)/12,12)) for H in L]
    print('flux a =',np.round(a,3),' (number of extra susies, T, H_ii-G^2/12):',sorted(set(S)))
# 2. cubic terms. Random gamma-traceless psi^1,psi^2,psi^3, antisymmetrised = the coefficient of the Grassmann cubic
gam=np.concatenate([g[i] for i in range(9)],axis=1); Pg=np.eye(144)-gam.T@gam/9
ps=[(Pg@rng.normal(size=144)).reshape(9,16) for _ in range(3)]; eta=rng.normal(size=16)
def cub(p,q,r):   # eta contracted with r inside delta; <p .. q>
    def dG(r):
        x=ein('a,jkab,ib->ijk',eta,g2,r); return .5*(x+np.moveaxis(x,(0,1,2),(1,2,0))+np.moveaxis(x,(0,1,2),(2,0,1)))
    w=ein('a,iab,jb->ij',eta,g,r); W=(w-w.T)/4
    D=dG(r)
    # order: p^T M(r) q with M even (eta r); W_+ rotates the index and the spinor
    rot=ein('ia,ij,ja->',p,W,q)+ein('ia,jk,jkab,ib->',p,W,g2,q)/4
    return np.array([rot, ein('ia,ab,ib->',p,sl(D),q)/24-ein('ia,ijk,jab,kb->',p,D,g,q)/2])
tot=0
for P in itertools.permutations(range(3)): tot=tot+np.linalg.det(np.eye(3)[list(P)])*cub(*[ps[i] for i in P])
print('cubic terms: from psi psidot %.6f, from psi G psi %.6f, sum %.2e'%(tot[0],tot[1],tot.sum()))
