# Mathematics: calibrated geometry (associative three-folds in flat R^7). Nothing here concerns cryptography, code-breaking or security.
# FLOATING check of the frame identities of the outer model at one slope: Sigma# = Lam_flat(N#, N_j d_j) + (lam-1) m^2 W^T (N_v - W) versus W^T Sigma (W d)
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.')); sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../local-model'))
import numpy as np; np.set_printoptions(precision=4,suppress=True,linewidth=170)
import base
from blend_data import graph,EPS,LAM,SCR as S_
t=5.5; e=EPS*np.exp((LAM-1)*t); m1=28; r=np.arange(-m1,m1+1); G0=graph(0.,m1); G1=graph(1.,m1)-G0       # (n,0) and (0,psi)
d=np.load(S_+'mid_final.npz'); k=int(np.argmin(abs(d['T']-t))); N_=d['N'][k]; m0=(N_.shape[-1]-1)//2; r0=np.arange(-m0,m0+1)
rng=np.random.default_rng(0); A,B=rng.uniform(0,2*np.pi,(2,400)); A[:100]*=.03; B[:100]*=.03
def ev(c,r,der=None):
    if der is not None: c=c*1j*(r[:,None] if der==0 else r[None,:])
    return np.einsum('...ij,ki,kj->k...',c,np.exp(1j*np.outer(A,r)),np.exp(1j*np.outer(B,r))).real
con=lambda f:(f[0],f[1]-f[2]/2,np.sqrt(3)/2*f[2]); jets=lambda c,r:con([ev(c,r),ev(c,r,0),ev(c,r,1)])
n,n1,n2=jets(G0,r); p,p1,p2=jets(G1,r); N,N1,N2=jets(N_,r0)
s3=np.sqrt(3.); # projection on horizontal (z = h = parts) and vertical
H=np.zeros((7,7)); H[6,6]=1
for a in range(3):
    for b in range(3): H[2*a,2*b]=H[2*a+1,2*b+1]=1/3
V=np.eye(7)-H
# psi_flat = component with two horizontal and two vertical slots = PSI - vertical volume form
vv=np.einsum('ijkl,ia,jb,kc,ld->abcd',base.PSI,V,V,V,V); FL=base.PSI-vv; hv=np.einsum('ijkl,ia,jb,kc,ld->abcd',base.PSI,H,V,V,V); print('PSI has no (1,3) and (3,1) part:',abs(hv).max(),abs(np.einsum('ijkl,ia,jb,kc,ld->abcd',base.PSI,H,H,H,V)).max())
# vertical Clifford product c(a) w = a x w : from phi
PH=base.PHI; cr=lambda a,w:np.einsum('ijk,ni,nj...->nk...',PH,a,w)
m2=(n1*n1).sum(1); m=np.sqrt(m2); Dm=np.einsum
flat=LAM*m2[:,None]*cr(n,p)+cr(n1,p1)+cr(n2,p2); flat2=LAM*m2[:,None]*cr(n,p)-cr(n1,p1)-cr(n2,p2); print('flat equation with cross product',abs(flat).max(),abs(flat2).max(),' c(n)^2=-1:',abs(cr(n,cr(n,p))+p).max())
S_ax=np.einsum('ijk,ni,nj->nk',PH,n1/m[:,None],n2/m[:,None]); print('n1 x n2 = s m^2 n, s =',np.round((S_ax*n).sum(1)[[0,200]],6))
np.savez(S_+'o7.npz')
print('c(n)psi1 - psi2 - lam c(n1)psi',abs(cr(n,p1)+p2-LAM*cr(n1,p)).max(),'  c(n)psi2 + psi1 - lam c(n2)psi',abs(cr(n,p2)-p1-LAM*cr(n2,p)).max())
ip=lambda a,b:np.einsum('ni,nij->nj',a,b)            # a.(columns of b)
Nh,Nv=np.einsum('ij,njk->nik',H,N),np.einsum('ij,njk->nik',V,N); tau=ip(n,N); X1,X2=ip(n1,N),ip(n2,N); xi1,xi2=X1/m2[:,None],X2/m2[:,None]
col=lambda v,x:v[:,:,None]*x[:,None,:]; crm=lambda a,M:np.einsum('ijk,ni,njc->nkc',PH,a,M)
W=Nv-e*(col(p1,xi1)+col(p2,xi2)+LAM*col(p,tau)); Nsh=-crm(n,Nh)-crm(n,Nv)+e*LAM*np.einsum('ijk,nic,nj->nkc',PH,Nh,p)
Ft=n+LAM*e*p; F1,F2=n1+e*p1,n2+e*p2; F=lambda a,b,c,d:np.einsum('ijkl,nia,njb,nkc,nld->nabcd',FL,*[x if x.ndim==3 else x[:,:,None] for x in (a,b,c,d)])
Sd=lambda na,M:-crm(n,crm(na,M)); WT=lambda M:np.einsum('nki,nkj->nij',W,M)
S1a,S2a=WT(Sd(n1,W)),WT(Sd(n2,W)); S1b=F(Ft,N,F2,Nsh)[:,0,:,0,:]; S1b=np.swapaxes(S1b,1,2); S2b=np.swapaxes(F(Ft,F1,N,Nsh)[:,0,0,:,:],1,2)
sg=np.sign((S1a*S1b).sum()); print('first order coefficients: direct - formula',abs(S1a-sg*S1b)[m2>1e-6].max(),abs(S2a-sg*S2b)[m2>1e-6].max(),'sign',sg,' size',abs(S1b).max(),' near core',abs(S1a-sg*S1b)[:100].max())
Y=sg*(np.swapaxes(F(Ft,N1,F2,Nsh)[:,0,:,0,:],1,2)+np.swapaxes(F(Ft,F1,N2,Nsh)[:,0,0,:,:],1,2))+(LAM-1)*m2[:,None,None]*WT(Nv-W)
print('size of the zero order part',abs(Y).max(),' symmetric part',abs(Y+np.swapaxes(Y,1,2)).max()/2)
# derivative of S^al by finite differences of the formula: evaluate at shifted points
def S_at(dA,dB):
    global A,B; A0,B0=A,B; A,B=A+dA,B+dB; n,n1,n2=jets(G0,r); p,p1,p2=jets(G1,r); N,_,_=jets(N_,r0); Nh,Nv=np.einsum('ij,njk->nik',H,N),np.einsum('ij,njk->nik',V,N)
    Ns=-crm(n,Nh)-crm(n,Nv)+e*LAM*np.einsum('ijk,nic,nj->nkc',PH,Nh,p); Ft=n+LAM*e*p; F1,F2=n1+e*p1,n2+e*p2; A,B=A0,B0
    return sg*np.swapaxes(F(Ft,N,F2,Ns)[:,0,:,0,:],1,2),sg*np.swapaxes(F(Ft,F1,N,Ns)[:,0,0,:,:],1,2)
h=1e-4; pa=[(x-y)/(2*h) for x,y in zip(S_at(h,0),S_at(-h,0))]; pb=[(x-y)/(2*h) for x,y in zip(S_at(0,h),S_at(0,-h))]; div=(pa[0]-pb[0]/2)+np.sqrt(3)/2*pb[1]
Z=Y-div/2; print('antisymmetric part of Y - (1/2) d_al S^al (should vanish)',abs(Z-np.swapaxes(Z,1,2)).max()/2,' S antisymmetric',abs(S1b+np.swapaxes(S1b,1,2)).max())
print('=== polynomial formulas for the singular-looking terms')
c=lambda a,M:-crm(a,M); cv=lambda a,v:-cr(a,v); Xt=Nh-col(n,tau); Jp1,Jp2=cv(n,p1),cv(n,p2); T=lambda M:np.swapaxes(M,1,2)
for sig in (1,-1): print('sigma',sig,'c(n2) - sigma J c(n1):',abs(c(n2,Nv)-sig*c(n,c(n1,Nv))).max())
sig=1 if abs(c(n2,Nv)-c(n,c(n1,Nv))).max()<1e-6 else -1
u=p1+sig*Jp2; chi=(p1-Jp2)/2; print('|p1+sig J p2|^2 = 4b?',np.nanmax(abs((u*u).sum(1)-4*(chi*chi).sum(1))),' alternative',abs(((p1-sig*Jp2)**2).sum(1)-4*(chi*chi).sum(1)).max(),'sig',sig)
Rm=col(p1,X1)+col(p2,X2); Th=lambda :0
cx=lambda v:-np.einsum('ijk,nic,nj->nkc',PH,Xt,v)            # c(X_c) v for the columns X_c
th=c(n1,cx(p1))+c(n2,cx(p2)); Jp=cv(n,p); a=-.5*th+.5*LAM*m2[:,None,None]*cx(Jp); print('psi_al X_al = -Theta/2 + lam m^2 c(X)J psi/2 :',abs(Rm-a).max(),' other sign',abs(Rm+.5*th+.5*LAM*m2[:,None,None]*cx(Jp)).max())
XX=np.einsum('nic,nid->ncd',Xt,Xt); b4=(u*u).sum(1); s=1
H2=.25*XX*b4[:,None,None]; cr_=np.einsum('nic,nid->ncd',th,cx(Jp)); H2=H2-.25*LAM*(cr_+T(cr_))+.25*LAM**2*XX*(m2*(p*p).sum(1))[:,None,None]
print('H2 formula',abs(H2-np.einsum('nic,nid->ncd',Rm,Rm)/m2[:,None,None]).max(),' size',abs(H2).max())
# G# and W~
b=(chi*chi).sum(1); Jc=cv(n,chi); BB=b[:,None,None]*V-col(chi,chi)-col(Jc,Jc); Wt=Nv-e*LAM*(.5*cx(Jp)+col(p,tau)); print('W^T B W = W~^T B W~ :',abs(T(W)@BB@W-T(Wt)@BB@Wt).max(),' B size',abs(BB).max())
mWW=m2[:,None,None]*(T(Nv)@Nv)-e*(T(Rm+LAM*m2[:,None,None]*col(p,tau))@Nv+T(Nv)@(Rm+LAM*m2[:,None,None]*col(p,tau)))+e*e*(H2+LAM*(T(Rm)@col(p,tau)+T(col(p,tau))@Rm)+LAM**2*(m2*(p*p).sum(1))[:,None,None]*np.einsum('nc,nd->ncd',tau,tau))
print('m^2 W^T W formula',abs(mWW-m2[:,None,None]*(T(W)@W)).max()); Gs=mWW+e*e*T(Wt)@BB@Wt; print('G# eigenvalues min, max',np.linalg.eigvalsh(Gs).min(),np.linalg.eigvalsh(Gs).max(),'  m^2+eps^2 b in',(m2+e*e*b).min(),(m2+e*e*b).max())
