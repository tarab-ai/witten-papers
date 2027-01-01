# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Spin expansion of the fields of 11d supergravity superspace on a Ricci-flat background, order theta^4 of H_ij = R_{+i+j}:
# nonlinear check R_{++}(theta) = G(theta)^2/12 at order theta^4, and the reduction of the 84-bilinears to J_ab.
import numpy as np, sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
from so9 import *; from grass import Gr; from jets import jets
ein=lambda *a:np.einsum(*a,optimize=True)
gr=Gr(16); n=-1.; kap=1.
J=gr.two(g2); B3=gr.two(g3)                       # J_ab=<th,g_ab th>, B_abc=<th,g_abc th>, degree 2
m22=lambda x,y:gr.mul(x,y,2,2)
def pair(A,B): # A[...i,K] B[...i,K] summed over last index axis
    return m22(A,B).sum(-2)
for d,seed in ((4,1),(5,2)):
    R,DR,DDR,err=jets(d,np.random.default_rng(seed)); Jd=J[:d,:d]; Bd=B3[:d,:d,:d]
    RJ=ein('abcd,cdK->abK',R,Jd)                         # R_ab.J
    DDRJ=ein('ijabcd,cdK->ijabK',DDR,Jd)
    def dot(X,Y): r=X.shape[:-3]; return pair(X.reshape(r+(d*d,-1)),np.broadcast_to(Y.reshape(d*d,-1),r+(d*d,Y.shape[-1])))
    E2=dot(DDRJ,Jd)                                      # D_iD_j R_abcd J_ab J_cd
    RR=sum(m22(RJ[:,m][:,None],RJ[:,m][None,:]) for m in range(d))   # R_im.J R_jm.J = - R_im.J R_mj.J
    # G_ijk=(n/8)(B_ilm R_jklm+cyc) ; <th,Gslash th> = G_jkl B_jkl
    Rp=np.zeros((9,)*4); Rp[:d,:d,:d,:d]=R              # the index i of B_ilm also runs over the flat directions
    G=ein('ilmK,jklm->ijkK',B3,Rp); G=n/8*(G+np.moveaxis(G,(0,1,2),(1,2,0))+np.moveaxis(G,(0,1,2),(2,0,1)))
    Bab=B3[:,:d,:d].reshape(9,d*d,-1)
    MM=sum(m22(Bab[j][:,None],Bab[j][None,:]) for j in range(9)).reshape(d,d,d,d,-1)      # B_jkl B_jab
    BBR=3*ein('ijklab,klabK->ijK',DDR,MM)
    x=ein('ijK,ijK->',BBR,E2)/ein('ijK,ijK->',E2,E2); print('d=%d  <th,(B.DDR)slash th> = x DDR J J, x = %.10f, error %.1e'%(d,x,np.abs(BBR-x*E2).max()))
    sym=lambda X:(X+np.swapaxes(X,0,1))/2
    H4=kap/4*sym(kap/192*(E2+RR)+n/576*BBR+kap/96*RR)
    G2=pair(G.reshape(729,-1),G.reshape(729,-1))
    tr=ein('iiK->K',H4); print('   H_ii(4) - G^2/12 : %.2e   size of G^2/12 %.3f'%(np.abs(tr-G2/12).max(),np.abs(G2/12).max()))
    a1=ein('iiK->K',sym(E2));b1=ein('iiK->K',RR); M=np.array([a1,b1]).T; c,res,_,_=np.linalg.lstsq(M,G2/12,rcond=None); print('   G^2/12 = a tr(DDR J J)+b tr(RJ RJ): best fit',c,'residual',np.abs(M@c-G2/12).max(),' coefficients used:',kap/4*(kap/192+n*x/576),kap/4*(kap/192+kap/96))
