# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# The quartic form T(p) = H_ij H_ij + ... of 11d supergravity fields on a null line, fixed by supersymmetry up to a total derivative.
# Fields with all weight on p ("+" = contraction with p): G_ijk=G_{+ijk}, psi_i=psi_{+i} (gamma_i psi_i=0), H_ij=R_{+i+j}, H_ii=G^2/12.
# Supersymmetry (kappa=1, <a,b>=a.b): rules of arXiv:hep-th/0212008 conventions.
import numpy as np, sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
from so9 import *
ein=lambda *a:np.einsum(*a,optimize=True)
rng=np.random.default_rng(0)
def sl(G): return ein('abc,abcxy->xy',G,g3)
def t(G): return (-ein('jkl,ijklxy->ixy',G,g4)+6*ein('ijk,jkxy->ixy',G,g2))/72
# projector on gamma-traceless psi (vector 144)
gam=np.concatenate([g[i] for i in range(9)],axis=1)          # 16 x 144
Pg=np.eye(144)-gam.T@gam/9
def rndG(): return asym3(rng.normal(size=(9,9,9)))
def rndH(tr):
    a=rng.normal(size=(9,9));a=a+a.T; return a-np.eye(9)*(np.trace(a)-tr)/9
# linear functionals of (psi, psidot), index [eta 16, i, 16]; they are kept as pair (A,Ad)
# <eta,X psi_i> with X=array(i,16,16)
def lin(X): return np.transpose(X,(1,0,2)).reshape(16,144)
def run(n):
    G,Gd,Gdd=rndG(),rndG(),rndG(); q=lambda A,B:ein('ikl,jkl->ij',A,B)
    H=rndH(np.trace(q(G,G))/12); Hd=rndH(np.trace(q(G,Gd))/6)
    s=sl(G); eta_d=-s/72                      # nabla_+ eta = eta_d eta
    B=-.5*ein('ij,jxy->ixy',H,g)+t(Gd)-s@t(G)/24-t(G)@s/72
    Bd=-.5*ein('ij,jxy->ixy',Hd,g)+t(Gdd)-(sl(Gd)@t(G)+s@t(Gd))/24-(t(Gd)@s+t(G)@sl(Gd))/72
    # variations as linear functionals of psi: dG[ijk] = eta^T M psi_l
    Z=np.zeros
    # dG_ijk=-(n/2)(<eta,g_jk psi_i>+cyc)
    dG=Z((9,9,9,9,16,16))
    for i in range(9):
        x=Z((9,9,9,9,16,16)); x[i,:,:,i]=g2; dG+=x
    dG=-(n/2)*(dG+np.moveaxis(dG,(0,1,2),(1,2,0))+np.moveaxis(dG,(0,1,2),(2,0,1)))
    # W_{+,ij}=1/4(<eta,g_i psi_j>-<eta,g_j psi_i>)
    gi=Z((9,9,9,16,16))                       # [i,j,l]: <eta,g_i psi_j>
    for j in range(9): gi[:,j,j]=g
    W=(gi-np.swapaxes(gi,0,1))/4
    # dGd = d/dtau(dG) with etadot + W.G : returns (psi part, psidot part)
    etT=eta_d.T
    dGd_dot=dG; w=ein('imlxy,mjk->ijklxy',W,G)
    dGd=ein('xz,ijklzy->ijklxy',etT,dG)+w+np.moveaxis(w,(0,1,2),(1,2,0))+np.moveaxis(w,(0,1,2),(2,0,1))
    # dH_ij = 1/4[<eta,g_i psidot_j>+<etadot,g_i psi_j>+(ij)] - [<t_i eta,psi_j>+(ij)]
    dH_dot=(gi+np.swapaxes(gi,0,1))/4
    tt=Z((9,9,9,16,16)); T_=np.transpose(t(G),(0,2,1))
    for j in range(9): tt[:,j,j]=T_
    dH=ein('xz,ijlzy->ijlxy',etT,dH_dot)-(tt+np.swapaxes(tt,0,1))
    L=lambda c,d:ein(c,d)
    zero=Z((9,16,16)); out=[]; names=[]
    def add(nm,a,ad): names.append(nm); out.append((lin(a),lin(ad)))
    add('H.H',2*ein('ij,ijlxy->lxy',H,dH),2*ein('ij,ijlxy->lxy',H,dH_dot))
    add('a Gd.Gd',2*ein('ijk,ijklxy->lxy',Gd,dGd),2*ein('ijk,ijklxy->lxy',Gd,dGd_dot))
    # b <psi_i,psidot_i>: <B eta,psidot> + <psi, Bd eta + B etadot> = <B eta,psidot> - <(Bd+B eta_d) eta,psi>
    add('b psi.psid',-np.transpose(Bd+B@eta_d,(0,2,1)),np.transpose(B,(0,2,1)))
    G2=q(G,G); dG2=2*ein('jkm,ikmlxy->ijlxy',G,dG); dG2=(dG2+np.swapaxes(dG2,0,1))/2
    add('c1 H.GG',ein('ij,ijlxy->lxy',H,dG2)+ein('ij,ijlxy->lxy',G2,dH),ein('ij,ijlxy->lxy',G2,dH_dot))
    add('c2 (G2_ij)^2',2*ein('ij,ijlxy->lxy',G2,dG2),zero)
    add('c3 (G.G)^2',2*np.trace(G2)*ein('iilxy->lxy',dG2),zero)
    X=ein('ilm,jln,kmn->ijk',G,G,G)
    add('c4 G^4 tetra',4*ein('ijk,ijklxy->lxy',X,dG),zero)
    # d1 <psi_i, Gslash psi_i>: 2*<psi_i, Gs B_i eta> = -2 <Gs B_i eta, psi_i>... (M antisymmetric: <dpsi,M psi>+<psi,M dpsi>=2<dpsi,M psi>)
    add('d1 psi G3 psi',2*np.transpose(B,(0,2,1))@s,zero)
    M=ein('ijk,jxy->ikxy',G,g)
    add('d2 psi G1 psi',2*ein('izx,ikzy->kxy',B,M),zero)
    # total derivatives d/dtau <eta, Y psi>: etadot, Ydot, psidot
    def td(nm,Y,Yd): add('D '+nm,ein('xz,izy->ixy',etT,Y)+Yd,Y)
    td('H g psi',ein('ij,ixy->jxy',H,g),ein('ij,ixy->jxy',Hd,g))
    td('Gd g2 psi',ein('ijk,ijxy->kxy',Gd,g2),ein('ijk,ijxy->kxy',Gdd,g2))
    td('G2 g psi',ein('ij,ixy->jxy',G2,g),ein('ij,ixy->jxy',q(G,Gd)+q(Gd,G),g))
    f=lambda A,B_:ein('ijk,klm,ijlxy->mxy',A,B_,g3)
    td('GG g3 psi',f(G,G),f(Gd,G)+f(G,Gd))
    h=lambda A,B_:ein('ijk,lmn,ijkxz,lmzy->nxy',A,B_,g3,g2)
    td('GG g3g2 psi',h(G,G),h(Gd,G)+h(G,Gd))
    # check of the trace constraint and gamma trace
    con=[np.abs(ein('ixy,iyz->xz',g,B)).max(), np.abs(lin(ein('iilxy->lxy',dH)-ein('ijk,ijklxy->lxy',G,dG)/6)@Pg).max(), np.abs(lin(ein('iilxy->lxy',dH_dot))@Pg).max()]
    return names,np.array([np.concatenate([(a@Pg).ravel(),(ad@Pg).ravel()]) for a,ad in out]),con
if __name__=='__main__':
    from fractions import Fraction as Fr
    for n in (-1.,-.5,0.,1.): 
        rng=np.random.default_rng(5); print('n =',n,' residual of d(H_ii - G^2/12) =',run(n)[2][1])
    rng=np.random.default_rng(7)
    rows=[];
    for _ in range(3):
        names,V,con=run(-1.); rows.append(V); print('gamma-trace of d psi, trace identities:',con)
    V=np.concatenate(rows,axis=1)           # combinations x with x V = 0
    u,sv,vt=np.linalg.svd(V.T,full_matrices=False)
    print('number of equations',V.shape[1],' unknowns',len(names),' singular values',np.array2string(sv,precision=3))
    null=vt[sv<1e-9*sv[0]]; print('dimension of solution space',len(null))
    for v in null:
        if abs(v[0])>1e-9: v=v/v[0]
        for a,b in zip(names,v): print('  %-14s %.12f  %s'%(a,b,Fr(float(b)).limit_denominator(20000)))
