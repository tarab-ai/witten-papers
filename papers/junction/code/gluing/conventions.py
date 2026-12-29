# Context (true and complete): mathematics, calibrated geometry (Cayley four-folds in flat eight-space, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""FLOATING POINT checks of the conventions of proof4.md, Section 1 (finite algebra; the statements are derived by hand in the text).
 1. second-order term of 1 - Phi/vol on graphs over the plane (z,s):  = (1/2)(|(d_h+i d_s)v + (d_x-i d_y) wbar|^2 + |(d_h - i d_s) wbar - (d_x+i d_y) v|^2) * const
 2. phi_N (Section 1 of existence/proof.md, coordinates t) pulled back by (z,v,w,h) -> (z,v,w,-h) is -phi_0,  phi_0 = dh^(dx dy+om) + Re(i dz dv dw)
 3. the one-wall solution for (1.2), and the phases of the vacua
 4. the profile psi of N after h -> -h: equation (1.2) without mass, turning of v round the core lines, values over the poles"""
import numpy as np, itertools
from scipy.special import iv as Iv
rng=np.random.default_rng(4)
def wedge(*fs):
    k=len(fs); n=len(fs[0]); out=np.zeros((n,)*k,complex)
    for p in itertools.permutations(range(k)):
        t=fs[p[0]]*round(np.linalg.det(np.eye(k)[list(p)]))
        for q in p[1:]: t=np.multiply.outer(t,fs[q])
        out+=t
    return out
e=np.eye(8,dtype=complex); dz,dv,dw,ds=[e[2*i]+1j*e[2*i+1] for i in range(4)]; J=[(0,1),(2,3),(4,5),(6,7)]
Phi=sum(wedge(e[a],e[b],e[c],e[d]) for (a,b),(c,d) in itertools.combinations(J,2)).real+wedge(dz,dv,dw,ds).real
def ev(F,X):
    for x in X: F=np.tensordot(x,F,(0,0))
    return F
R=[]
for _ in range(20):
    B=rng.normal(size=(4,2))+1j*rng.normal(size=(4,2)); t=1e-3; P=np.zeros((4,8)); P[0,0]=P[1,1]=P[2,6]=P[3,7]=1    # x,y,h,sigma
    P[:,2],P[:,3],P[:,4],P[:,5]=t*B[:,0].real,t*B[:,0].imag,t*B[:,1].real,t*B[:,1].imag
    ang=(1-ev(Phi,P).real/np.sqrt(np.linalg.det(P@P.T)))/t**2; v,W=B[:,0],np.conj(B[:,1])                     # W = wbar
    q=abs(v[2]+1j*v[3]+W[0]-1j*W[1])**2+abs(W[2]-1j*W[3]-v[0]-1j*v[1])**2; R.append(ang/q)
print('1. ratio second-order term / (|.|^2+|.|^2): min %.6f max %.6f'%(min(R),max(R)))
f=np.eye(7,dtype=complex); w3=np.exp(2j*np.pi/3); Dz,Dv,Dw=[f[2*i]+1j*f[2*i+1] for i in range(3)]; Dh=f[6]
for sg in (1,-1):
    T=[(Dz+Dv+Dw)/3**.5,(Dz+w3*Dv+Dw/w3)/3**.5,(Dz+Dv/w3+w3*Dw)/3**.5]                                      # t in terms of (z,v,w)
    pN=sum(wedge(sg*Dh,t.real,t.imag) for t in T)+wedge(*T); p0=sum(wedge(Dh,f[2*i],f[2*i+1]) for i in range(3))+1j*wedge(Dz,Dv,Dw)
    print('2. h -> %+d h: |phi_N - phi_0| = %.1e, |phi_N + phi_0| = %.1e'%(sg,abs((pN-p0).real).max(),abs((pN+p0).real).max()))
nu=np.arange(-40,41)+1/3
def wall(y,h):
    r,p=np.hypot(y,h),np.arctan2(y,h); return (Iv(abs(nu),r)*np.exp(1j*nu*p)).sum(),np.conj(w3)*(Iv(abs(nu),r)*np.exp(1j*nu*(p-np.pi))).sum()
r0=0
for _ in range(50):
    y,h=rng.uniform(-4,4,2); d=1e-3; D=lambda g:(8*(g(d)-g(-d))-(g(2*d)-g(-2*d)))/12/d
    if y*(y-3*d)<0 or abs(y)<.01: continue
    Ph,Qh,Py,Qy=D(lambda t:wall(y,h+t)[0]),D(lambda t:wall(y,h+t)[1]),D(lambda t:wall(y+t,h)[0]),D(lambda t:wall(y+t,h)[1]); P_,Q_=wall(y,h)
    r0=max(r0,abs(Ph-P_-1j*Qy)/np.exp(np.hypot(y,h)),abs(Qh+Q_-1j*Py)/np.exp(np.hypot(y,h)))
print('3. wall, residual of (1.2): %.1e;  Q e^h at the bottom, y>0: %s, y<0: %s; P e^-h at the top %s'%(r0,*[np.round(wall(y,-9)[1]*np.exp(-9),4) for y in (6,-6)],np.round(wall(1,9)[0]*np.exp(-9),4)))
o=np.load(str(__import__('pathlib').Path(__file__).resolve().parent / '../existence/data/outer_hp.npz')); M=int(o['M']); m=np.arange(-M,M+1); lam=float(o['lam'])
from scipy.optimize import least_squares
val=lambda c,a,b:np.exp(1j*a*m)@c@np.exp(1j*b*m); cf=lambda c:np.conj(c[::-1,::-1]); zc,hc,vc=o['z'],o['h'],o['vb']; wc=cf(vc[::-1,::-1])
N=lambda a,b:(val(zc,a,b),val(vc,a,b),val(wc,a,b),val(hc,a,b).real)                                            # already with h -> -h
def at(z,h,x0):
    s=least_squares(lambda x:(lambda q:[q[0].real-z.real,q[0].imag-z.imag,q[3]-h])(N(*x)),x0,xtol=1e-14,ftol=1e-14,gtol=1e-14); assert abs(s.fun).max()<1e-9; return s.x
def fld(X,x0): r=np.linalg.norm(X); q=N(*at(complex(X[0],X[1])/r,X[2]/r,x0)); return r**lam*np.array([q[1],np.conj(q[2])])
res=0;cnt=0
while cnt<8:
    x0=rng.uniform(0,2*np.pi,2); q=N(*x0); X=np.array([q[0].real,q[0].imag,q[3]]); d=1e-3
    try: G=[sum(c*fld(X+k*d*np.eye(3)[i],x0) for k,c in ((-2,1/12),(-1,-2/3),(1,2/3),(2,-1/12)))/d for i in range(3)]
    except AssertionError: continue
    cnt+=1; res=max(res,abs(G[2][0]+G[0][1]-1j*G[1][1]),abs(G[2][1]-G[0][0]-1j*G[1][0]))
print('4. psi: residual of d_h P = -(d_x - i d_y)Q, d_h Q = (d_x + i d_y)P: %.1e'%res)
for j in range(3):
    c=2*np.pi*j/3; u=N(c,c)[0]; rho=.05; x=None
    for a0 in np.linspace(0,2*np.pi,24):
        try: x=at(np.sqrt(1-rho**2)*u,rho,np.array([c+.35*np.cos(a0),c+.35*np.sin(a0)])); break
        except AssertionError: pass
    vs=[]
    for p in np.linspace(0,2*np.pi,49): h,y=rho*np.cos(p),rho*np.sin(p); x=at((np.sqrt(1-h*h-y*y)+1j*y)*u,h,x); q=N(*x); vs.append((q[1],np.conj(q[2])))
    print('   ray',np.round(u,3),': turns of (P,Q) for one positive turn in (h,y), y to the left of the ray:',[float(np.round(np.unwrap(np.angle(np.array(vs)[:,i]))[[0,-1]]@[-1,1]/2/np.pi,4)) for i in (0,1)])
for k in (1,2): q=N(0,2*np.pi*k/3); print('   over the pole h = %+.0f: v = %s, w = %s'%(q[3],np.round(q[1],6),np.round(q[2],6)))
