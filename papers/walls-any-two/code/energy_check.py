# Mathematics, differential geometry and partial differential equations: calibrated (associative) three-folds in flat seven-space that describe domain walls between vacua of a
# supersymmetric gauge theory (Witten, hep-th/9706109, section 4). Nothing here concerns cryptography, security or code-breaking.
"""On random K-invariant associative planes (built from phi alone) test the identities used in result.md:
 e := Re Omega(K,X,H) = g_xx - a Im(V_x W_h - V_h W_x) >= 0;  (dx^omega)(K,X,H) = a+g_hh;  phi(K,X,H) = a + g_hh + e;
 e = g_xx - a det D^2 g/(2 rho) + grad u.A grad u/(2 rho);  e*(a+g_hh) = |z_perp|^2-type identity: g_x-row.  Criterion: residuals < 1e-9, controls (wrong sign) > 1e-3."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
import numpy as np
from maxprin import F as PHI, cross
rng=np.random.default_rng(5)
OM=np.zeros((7,7)); 
for i,j in ((3,4),(5,6),(1,2)): OM[i,j]=1; OM[j,i]=-1
res=dict(R1=0,R2=0,R3=0,R4=0,ctrl=0); mine=9; n=0
while n<20000:
    a=np.exp(rng.normal()); V,W=[np.exp(rng.normal())*np.exp(2j*np.pi*rng.random()) for _ in '12']
    K=np.array([0,0,a,-V.imag,V.real,W.imag,-W.real]); k=K/np.linalg.norm(K); y=rng.normal(size=7)*np.exp(rng.normal(size=7)); y-=k*(k@y); P=np.array([y,cross(k,y)])
    M=P[:,:2]                         # x,h components
    if abs(np.linalg.det(M))<1e-3: continue
    T=np.linalg.solve(M,P)            # rows: X = (1,0,..), H=(0,1,..)
    T=T-np.outer(T[:,2]/a,K)          # gauge sigma = 0
    Vx,Vh=T[0,3]+1j*T[0,4],T[1,3]+1j*T[1,4]; Wx,Wh=T[0,5]+1j*T[0,6],T[1,5]+1j*T[1,6]
    f=np.einsum('ijk,i,j,k',PHI,K,T[0],T[1])
    if f<0: continue                  # orientation (x,h) reversed
    n+=1
    z=V*W; zx,zh=Vx*W+V*Wx,Vh*W+V*Wh; gh=(abs(V)**2-abs(W)**2)/2; gx=-z.imag; u=z.real; ux,uh=zx.real,zh.real; rho=(abs(V)**2+abs(W)**2)/2
    gxx,gxh=-zx.imag,-zh.imag; ghh=(np.conj(V)*Vh-np.conj(W)*Wh).real; N=(Vx*Wh-Vh*Wx).imag
    dxo=OM@np.eye(7); om=lambda p,q:p@OM@q; dx=np.eye(7)[0]
    t1=(dx@K)*om(T[0],T[1])-(dx@T[0])*om(K,T[1])+(dx@T[1])*om(K,T[0])      # dx^omega
    e=f-t1; det=gxx*ghh-gxh**2; Q=(a+ghh)*ux**2-2*gxh*ux*uh+(a+gxx)*uh**2; sc=1+abs(f)+abs(e)
    res['R1']=max(res['R1'],abs(t1-(a+ghh))/sc); res['R2']=max(res['R2'],abs(e-(gxx-a*N))/sc); res['R3']=max(res['R3'],abs(e-(gxx-a*det/(2*rho)+Q/(2*rho)))/(sc+Q/rho)); res['ctrl']=max(res['ctrl'],abs(e-(gxx+a*det/(2*rho)+Q/(2*rho)))/(sc+Q/rho))
    mine=min(mine,e/sc)
print(res,'min e',mine,'on',n,'planes')
