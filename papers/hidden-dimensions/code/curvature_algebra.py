# Lemma 6.8: every curvature constant
import numpy as np, itertools, sympy as sp
from fractions import Fraction as Fr
n=7; I=np.eye(n); rng=np.random.default_rng(11)
# --- (i) the coefficients 8 (or 12) and 4 in <Lap Rm,Rm>: on symmetric Einstein spaces 2c|R|^2 = 8 tr hatR^3 + 4 tr M^3 must hold.
def sphere(n):
    I=np.eye(n); return np.einsum('ik,jl->ijkl',I,I)-np.einsum('il,jk->ijkl',I,I)
def cpn(m):
    N=2*m; I=np.eye(N); J=np.zeros((N,N))
    for a in range(m): J[2*a,2*a+1]=-1; J[2*a+1,2*a]=1
    return sphere(N)+np.einsum('ik,jl->ijkl',J,J)-np.einsum('il,jk->ijkl',J,J)+2*np.einsum('ij,kl->ijkl',J,J)
def prod(A,B):
    a,b=A.shape[0],B.shape[0]; R=np.zeros((a+b,)*4); R[:a,:a,:a,:a]=A; R[a:,a:,a:,a:]=B; return R
def cub(R):
    N=R.shape[0]; H=R.reshape(N*N,N*N)/2; M=R.transpose(0,2,1,3).reshape(N*N,N*N)   # H acts on Lambda^2 as hatR (full index sums /2)
    return np.trace(H@H@H), np.trace(M@M@M)
rows=[]; rhs=[]
for name,R in (('S^3',sphere(3)),('S^7',sphere(7)),('CP^2',cpn(2)),('CP^3',cpn(3)),('S^2xS^2',prod(sphere(2),sphere(2))),('S^4xS^4',prod(sphere(4),sphere(4)))):
    Ric=np.einsum('iaib->ab',R); c=Ric[0,0]; assert np.allclose(Ric,c*np.eye(R.shape[0]))
    h,m=cub(R); rows.append((h,m)); rhs.append(2*c*(R**2).sum()); print('%-8s c=%g  2c|R|^2=%g  8trH^3+4trM^3=%g'%(name,c,rhs[-1],8*h+4*m))
sol=np.linalg.lstsq(np.array(rows),np.array(rhs),rcond=None); print('least squares for the two coefficients (must be 8, 4):',sol[0],' residual',sol[1])
# --- (ii) generic Ricci-flat tensors: M on Lambda^2 equals hatR, |hatR|^2=|R|^2/4, |M on S^2_0|^2 = 3/4 |R|^2, traces 0
def proj(A):
    A=(A-A.transpose(1,0,2,3))/2; A=(A-A.transpose(0,1,3,2))/2; A=(A+A.transpose(2,3,0,1))/2
    return A-(A+A.transpose(0,2,3,1)+A.transpose(0,3,1,2))/3
def weyl(R):
    n=R.shape[0]; I=np.eye(n); Ric=np.einsum('iaib->ab',R); s=np.trace(Ric); S=(Ric-s/(2*(n-1))*I)/(n-2)
    return R-(np.einsum('ik,jl->ijkl',S,I)+np.einsum('jl,ik->ijkl',S,I)-np.einsum('il,jk->ijkl',S,I)-np.einsum('jk,il->ijkl',S,I))
W=weyl(proj(rng.normal(size=(n,)*4))); W/=np.linalg.norm(W)
M=W.transpose(0,2,1,3).reshape(49,49); T=np.zeros((49,49))
for i in range(7):
    for j in range(7): T[7*i+j,7*j+i]=1
Pa=(np.eye(49)-T)/2; Ps=(np.eye(49)+T)/2; H=W.reshape(49,49)/2
print('M|Lambda^2 = hatR:',np.abs(Pa@M@Pa-H).max(),' |hatR|^2=',(H**2).sum(),' |M_S|^2=',((Ps@M@Ps)**2).sum(),' traces',np.trace(H),np.trace(Ps@M@Ps))
# --- (iii) sup over trace-free 21-dim symmetric: 19/sqrt(420); largest eigenvalue bound: |Weyl(h^h)|^2 = 5/3 - (14/5)(tr h^4 - 1/7)
for _ in range(3):
    h=rng.normal(size=(7,7)); h=h+h.T; h-=np.trace(h)/7*I; h/=np.linalg.norm(h); x=np.trace(h@h@h@h)
    A=np.einsum('ik,pq->ipkq',h,h)-np.einsum('iq,pk->ipkq',h,h); wA=weyl(A)
    print('|Weyl(h^h)|^2 - [5/3-(14/5)(tr h^4-1/7)] = %.2e'%((wA**2).sum()-(5/3-14/5*(x-1/7))),'  2<Rh,h>-<Rm,h^h> = %.2e'%(2*np.einsum('ipkq,pq,ik',W,h,h)-(W*A).sum()))
# --- (iv) |R_v|^2 <= |Rm|^2/5: tangential part T of Rm has Ricci = -R_v, and |T|^2 >= 4|rho|^2/(6-2) in dimension 6
v=I[0]; X=np.einsum('iajb,i,j->ab',W,v,v); Tt=W[1:,1:,1:,1:]; print('Ric(T)+R_v:',np.abs(np.einsum('iaib->ab',Tt)+X[1:,1:]).max(),'  |T|^2-|R_v|^2 =',(Tt**2).sum()-(X**2).sum(),'>=0')
# --- (v) module of nabla Rm: dimension from Weyl's formula for SO(7), highest weight (3,2,0); exact mean 1/231 by the 6 pairings
def dimB3(l):
    r=[sp.Rational(5,2),sp.Rational(3,2),sp.Rational(1,2)]; L=[a+b for a,b in zip(l,r)]; d=sp.Integer(1)
    for i in range(3):
        d*=L[i]/r[i]
        for j in range(i+1,3): d*=(L[i]**2-L[j]**2)/(r[i]**2-r[j]**2)
    return d
print('dim [2,2] =',dimB3((2,2,0)),' dim [3,2] =',dimB3((3,2,0)))
rows=[]
for t in range(720):
    Q,_=np.linalg.qr(rng.normal(size=(n,4))); a=Q[:,0]+1j*Q[:,1]; b=Q[:,2]+1j*Q[:,3]; w=np.outer(a,b)-np.outer(b,a)
    rows.append((np.einsum('m,ia,jb->miajb',a,w,w)*np.exp(1j*rng.uniform(0,6.3))).real.ravel())
U,s,Vt=np.linalg.svd(np.array(rows),full_matrices=False); r=int((s>1e-8*s[0]).sum()); B=Vt[:r]
Z=(rng.normal(size=r)@B).reshape((n,)*5); Z/=np.linalg.norm(Z)
print('rank',r,' first Bianchi',np.abs(Z+Z.transpose(0,1,3,4,2)+Z.transpose(0,1,4,2,3)).max(),' second Bianchi',np.abs(Z+Z.transpose(1,2,0,3,4)+Z.transpose(2,0,1,3,4)).max(),' Ricci trace',np.abs(np.einsum('miaib->mab',Z)).max())
# Z(v; v,a,v,b): symmetrise over the slots (0,1,3); sphere mean of |.|^2 = (1/693) sum over 6 pairings (traces vanish)
Y=Z.transpose(0,1,3,2,4); tot=[ (Y*Y.transpose(*p,3,4)).sum() for p in itertools.permutations(range(3))]
print('six pairings:',np.round(tot,10),' sum =',sum(tot),' mean of |Z_v|^2/|Z|^2 = sum/(7*9*11) = 1/%.6f'%(693/sum(tot)))
print('max = 693*(1/231)/20 =',Fr(693,231*20))
# is the image of Z -> Z_v all of S^2_0(v^perp) and a multiple of an isometry (Schur)?
C=B.reshape(r,7,7,7,7,7)[:,0,0,:,0,:].reshape(r,49); ev=np.linalg.eigvalsh(C.T@C); print('eigenvalues of Z_v Z_v^*: number non-zero',(ev>1e-9).sum(),' min/max',ev[ev>1e-9].min(),ev.max())
