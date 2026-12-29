# Context (true and complete): mathematics, calibrated geometry (Cayley four-folds in flat eight-space, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""FLOATING POINT test of the formulas of the paper study/note-junction/junction.tex in ITS conventions (one frame for everything:
phi = dh^(dx dy+om)+Re(i dz dv dw), c(X)w=-X x w, [X,Y,Z] = the vector dual to *phi(X,Y,Z,.)).  Not part of any proof."""
import numpy as np, itertools
rng=np.random.default_rng(7)
def wedge(*fs):
    k=len(fs); n=len(fs[0]); out=np.zeros((n,)*k,complex)
    for p in itertools.permutations(range(k)):
        t=fs[p[0]]*round(np.linalg.det(np.eye(k)[list(p)]))
        for q in p[1:]: t=np.multiply.outer(t,fs[q])
        out+=t
    return out
I=np.eye(7,dtype=complex)                                     # x,y,v1,v2,w1,w2,h
dz,dv,dw=I[0]+1j*I[1],I[2]+1j*I[3],I[4]+1j*I[5]; dh=I[6]
phi=(sum(wedge(dh,I[2*i],I[2*i+1]) for i in range(3))+1j*wedge(dz,dv,dw)).real
star=np.zeros((7,)*4)                                         # *phi
for a,b,c in itertools.combinations(range(7),3):
    if abs(phi[a,b,c])<1e-12: continue
    r=[i for i in range(7) if i not in(a,b,c)]; s=round(np.linalg.det(np.eye(7)[[a,b,c]+r]))
    for p in itertools.permutations(range(4)): star[tuple(r[i] for i in p)]+=phi[a,b,c]*s*round(np.linalg.det(np.eye(4)[list(p)]))
cr=lambda X,Y:np.einsum('abc,a,b->c',phi,X,Y); br=lambda X,Y,Z:np.einsum('abcd,a,b,c->d',star,X,Y,Z)
e=0
for _ in range(20):
    X,Y,Z=rng.normal(size=(3,7)); G=np.array([[p@q for q in(X,Y,Z)] for p in(X,Y,Z)]); e=max(e,abs(br(X,Y,Z)@br(X,Y,Z)+np.einsum('abc,a,b,c',phi,X,Y,Z)**2-np.linalg.det(G)))
print('1. |[X,Y,Z]|^2+phi^2 = |X^Y^Z|^2 : %.1e'%e)
V=np.array([2,3,4,5]); H=np.array([0,1,6])
def uv(P,Q): o=np.zeros(7); o[2],o[3],o[4],o[5]=P.real,P.imag,Q.real,-Q.imag; return o       # P=v, Q=conj w
def PQ(o): return o[2]+1j*o[3],o[4]-1j*o[5]
c=lambda X,w:-cr(X,w); e=0; E7=np.eye(7)
for _ in range(10):
    P,Q=rng.normal(size=2)+1j*rng.normal(size=2); w=uv(P,Q)
    for ax,t in((6,(-1j*P,1j*Q)),(0,(-1j*Q,-1j*P)),(1,(-Q,P))): e=max(e,abs(c(E7[ax],w)-uv(*t)).max())
print('2. c(e_h)=(-iP,iQ), c(e_x)=(-iQ,-iP), c(e_y)=(-Q,P): %.1e'%e)
o=np.load(str(__import__('pathlib').Path(__file__).resolve().parent / '../existence/data/outer_hp.npz')); M=int(o['M']); m=np.arange(-M,M+1); lam=float(o['lam'])
zc,hc,vc=o['z'],-o['h'],o['v']; cf=lambda q:np.conj(q[::-1,::-1])
# four possible readings of the stored data (v or its mirror image, sign of h); the right one is found by the profile equation
def ev(C,a,b,i,j): f=np.exp(1j*a*m)*1.; g=np.exp(1j*b*m); return f@((1j*m[:,None])**i*C*(1j*m[None,:])**j)@g
def jet(C,x):                                                # derivatives by x1,x2 up to order 2 at the point x
    a,b=x[0],-x[0]/2+3**.5/2*x[1]; d=lambda i,j:ev(C,a,b,i,j); s=3**.5/2
    return d(0,0),d(1,0)-d(0,1)/2,s*d(0,1),d(2,0)-d(1,1)+d(0,2)/4,s*(d(1,1)-d(0,2)/2),s*s*d(0,2)
EPS=.40925; best=None
cj=lambda q:cf(q[::-1,::-1])                                   # stored function v -> the function w with coefficients conj(c)
for name,(A,B,sg) in {(k,t):(o[k],cj(o[k]),t) for k in('v','vb') for t in(1,-1)}.items():
    r=[];
    for _ in range(6):
        x=rng.uniform(0,6,2); z,hh,v,w=jet(zc,x),jet(sg*o['h'],x),jet(A,x),jet(B,x)
        n=[np.array([z[k].real,z[k].imag,0,0,0,0,hh[k].real]) for k in range(6)]; p=[uv(v[k],np.conj(w[k])) for k in range(6)]
        r.append(abs(lam*(n[1]@n[1])*c(n[0],p[0])+c(n[1],p[1])+c(n[2],p[2])).max())
    print('   data',name,'residual of the profile equation %.1e'%max(r))
    if max(r)<1e-8 and best is None: best=(A,B,sg)   # both zeros are the same surface, with opposite orientations of T^2; the first has n_1 x n_2=-m^2 n
A,B,sg=best; R={}
def upd(k,v): R[k]=max(R.get(k,0),float(np.abs(v).max()))
for _ in range(40):
    x=rng.uniform(0,6,2); z,hh,v,w=jet(zc,x),jet(sg*o['h'],x),jet(A,x),jet(B,x)
    n=[np.array([z[k].real,z[k].imag,0,0,0,0,hh[k].real]) for k in range(6)]; p=[uv(v[k],np.conj(w[k])) for k in range(6)]
    m2=n[1]@n[1]; mm=m2**.5; J=np.array([c(n[0],E7[i]) for i in V]).T[V]; Jf=lambda w:c(n[0],w); P0=p[0]; eps=.02
    upd('n conformal: |n_1|=|n_2|, n_1.n_2=0',[m2-n[2]@n[2],n[1]@n[2]])
    upd('n_1 x n_2 = -m^2 n (x,y,h)',np.cross(n[1][H],n[2][H])+m2*n[0][H])
    upd('c(n_2)=-J c(n_1)',c(n[2],P0)+Jf(c(n[1],P0)))
    upd('psi_2=J psi_1-lam c(n_1)psi',p[2]-Jf(p[1])+lam*c(n[1],P0))
    F=[n[0]+lam*eps*P0,n[1]+eps*p[1],n[2]+eps*p[2]]; vol=lambda a,b,cc:np.array([np.linalg.det(np.array([a[V],b[V],cc[V],E7[i][V]])) for i in range(7)])
    q=[a.copy() for a in F]; hv=lambda a:(np.where(np.isin(range(7),H),a,0),np.where(np.isin(range(7),V),a,0))
    sgn=np.sign(br(E7[2],E7[3],E7[4])[5]); fl=br(*F)-sgn*vol(*F)
    upd('Lemma 5.2: flat part of [F_t,F_1,F_2] = 0',fl); upd('defect = lam eps^3 vol(psi,psi_1,psi_2,.)',br(*F)-sgn*lam*eps**3*vol(P0,p[1],p[2]))
    chi=(p[1]-Jf(p[2]))/2; b=chi@chi; Pi=lambda w:(chi@w*chi+Jf(chi)@w*Jf(chi))/b
    X=n[1]*.3-n[2]*.8; lhs=[(X@n[1])/m2,(X@n[2])/m2]; Th=c(n[1],c(X,p[1]-Jf(p[2])))
    upd('psi_a X_a = -Th/2+(lam/2) m^2 c(X)J psi',p[1]*lhs[0]*m2+p[2]*lhs[1]*m2+Th/2-lam/2*m2*c(X,Jf(P0))); upd('|Th|^2=4m^2|X|^2 b',Th@Th-4*m2*(X@X)*b); upd('Th in Pi',Th-Pi(Th))
    # dbar chi = -(1/2) lam(lam+1) m^2 psi - c(n_1) psi_2
    dJ=lambda k,w:c(n[k],w); chi1=(p[3]-dJ(1,p[2])-Jf(p[4]))/2; chi2=(p[4]-dJ(2,p[2])-Jf(p[5]))/2
    upd('dbar chi = -lam(lam+1)m^2 psi/2 - c(n_1)psi_2',chi1+Jf(chi2)+lam*(lam+1)*m2*P0/2+c(n[1],p[2]))
    # model form: Sig w = -J c(n_1) dbar w ; kin = |.|_perp^2+beta|.|_Pi^2 ; G^{-1}
    d1,d2=[uv(*(rng.normal(size=2)+1j*rng.normal(size=2))) for _ in(0,1)]; db=d1+Jf(d2); Sg=-Jf(c(n[1],d1)+c(n[2],d2)); upd('Sigma w=-J c(n_1) dbar w',Sg+Jf(c(n[1],db)))
    rho=1/(m2+eps**2*b); beta=m2*rho; Gi=lambda w:Pi(w)/m2+(w-Pi(w))*rho; upd('kin_eps formula',Gi(Sg)@Sg-((db-Pi(db))@(db-Pi(db))+beta*Pi(db)@Pi(db)))
    w=uv(*(rng.normal(size=2)+1j*rng.normal(size=2))); pt=[chi,Jf(chi)]; et=[-eps*rho*(q@w) for q in pt]; nh=n[1]*et[0]+n[2]*et[1]; nu=w+F[1]*et[0]+F[2]*et[1]
    B1=w-eps**2*rho*b*Pi(w); u2=eps*((p[1]-pt[0])*et[0]+(p[2]-pt[1])*et[1]); nv=np.where(np.isin(range(7),V),nu,0)
    upd('nu(w)=nu_h+B1 w+u2',nu-nh-B1-u2); upd('| |u2| - lam eps |nu_h||psi|/2 |',np.linalg.norm(u2)-lam*eps/2*np.linalg.norm(nh)*np.linalg.norm(P0))
    Gw=m2*w+eps**2*b*(w-Pi(w)); upd('|nu_h|^2+|B1w|^2=rho<Gw,w>',nh@nh+B1@B1-rho*(Gw@w)); jw=Jf(w); ej=[-eps*rho*(q@jw) for q in pt]; nuj=jw+F[1]*ej[0]+F[2]*ej[1]
    upd('J w+F_2 eta^1-F_1 eta^2=nu(Jw)',jw+F[2]*et[0]-F[1]*et[1]-nuj)
    # the linearisation, vertical: flat part of [w_t,F_1,F_2]+[F_t,w_1,F_2]+[F_t,F_1,w_2] tested with J w' = m^2<w_t,w'>+<Sig w,w'> (up to one sign)
    wt,wp=[uv(*(rng.normal(size=2)+1j*rng.normal(size=2))) for _ in(0,1)]; L=lambda br_:br_(wt,F[1],F[2])+br_(F[0],d1,F[2])+br_(F[0],F[1],d2); flb=lambda a,b_,c_:br(a,b_,c_)-sgn*vol(a,b_,c_)
    val=L(flb)@Jf(wp); tgt=m2*wt@wp+Sg@wp; R.setdefault('sgn',[]).append(val/tgt)
    tt=eps**2*(b*(wt-Pi(wt))@wp); # vol part of the time derivative without Delta
s=R.pop('sgn'); print('   (2.2) ratio flat part / (m^2<w_t,w^>+<Sig w,w^>): min %.9f max %.9f'%(min(s),max(s)))
for k,v in R.items(): print('   %-60s %.1e'%(k,v))

# equivariance; the reading used here has th2,th3 exchanged against X_C(th), so P0 is th->(th3,th1,th2); Z P0: th+2pi/3; R2: th2<->th3; R1: th->(-th1,-th3,-th2)
f=lambda a,b:(ev(zc,a,b,0,0),ev(sg*o['h'],a,b,0,0).real,ev(A,a,b,0,0),ev(B,a,b,0,0)); om3=np.exp(2j*np.pi/3); T={}
for _ in range(20):
    a,b=rng.uniform(0,6,2); c3=-a-b; q=f(a,b)
    for nm,q2,g in (('P0',f(c3,a),(q[0],q[1],om3*q[2],q[3]/om3)),('ZP0',f(a+2*np.pi/3,b+2*np.pi/3),(om3*q[0],q[1],om3*q[2],om3*q[3])),
        ('R2',f(a,c3),(q[0],-q[1],q[3],q[2])),('R1',f(-a,-c3),(np.conj(q[0]),q[1],np.conj(q[2]),np.conj(q[3])))): T[nm]=max(T.get(nm,0),max(abs(x-y) for x,y in zip(q2,g)))
print('3. equivariance of (n,psi) in the coordinates th:',{k:'%.0e'%v for k,v in T.items()},' n(th=0)=',np.round(f(0,0)[0],12),np.round(f(0,0)[1],12))
for k in (1,2): q=f(0*1.,2*np.pi*k/3) if False else f(2*np.pi*k/3,0.); print('   th=(2pi k/3,0,-2pi k/3), k=%d: h=%.6f v=%s w=%s'%(k,q[1],np.round(q[2],9),np.round(q[3],9)))
# first-order system near the ray z>0 in s, s^3=h+iy, p=P-Q, q=P+Q: 2 d_{conj chi} p=-q_x, 2 d_chi q=p_x (by hand; test on u=r^lam psi)
from scipy.optimize import least_squares
def at(X,x0): s_=least_squares(lambda x:(lambda q:[q[0].real-X[0],q[0].imag-X[1],q[1]-X[2]])(f(*x)),x0,xtol=1e-15,ftol=1e-15,gtol=1e-15); assert abs(s_.fun).max()<1e-10; return s_.x
def fld(X,x0): r=np.linalg.norm(X); q=f(*at(X/r,x0)); return r**lam*np.array([q[2]-np.conj(q[3]),q[2]+np.conj(q[3])])
e=0;n_=0
while n_<6:
    x0=rng.uniform(0,6,2); q=f(*x0); X=np.array([q[0].real,q[0].imag,q[1]]); d=1e-3
    try: G_=[sum(c_*fld(X+k*d*np.eye(3)[i],x0) for k,c_ in ((-2,1/12),(-1,-2/3),(1,2/3),(2,-1/12)))/d for i in range(3)]
    except AssertionError: continue
    n_+=1; e=max(e,abs(G_[2][0]+1j*G_[1][0]+G_[0][1]),abs(G_[2][1]-1j*G_[1][1]-G_[0][0]))
print('4. p_h+i p_y=-q_x, q_h-i q_y=p_x for r^lam psi: %.1e'%e)
# --- 5. Sections 7-9 of the paper: the wall (7.2), (7.3) and the tail T_+ of Proposition 9.4 (floating point, differences of step H)
from scipy.special import iv
def wall(y,h,s=1):
    r=np.hypot(y,h); b=np.arctan2(y,h); nu=np.arange(-60,61)+1/3; I=iv(abs(nu),r)
    return (I*np.exp(1j*nu*b)).sum(), np.exp(-2j*np.pi/3)*(I*np.exp(1j*nu*(b-np.pi))).sum()
H=1e-4; om=np.exp(2j*np.pi/3); e=0
for y,h in ((.7,.4),(-1.3,.8),(2.,-1.1),(-.6,-.9),(.2,1.7)):
    P,Q=wall(y,h); d=lambda i,a,b:(wall(y+a*H,h+b*H)[i]-wall(y-a*H,h-b*H)[i])/(2*H)
    e=max(e,abs(d(0,0,1)-P+(-1j)*d(1,1,0)),abs(d(1,0,1)+Q-1j*d(0,1,0)))                 # (d_h-1)P=-DQ, (d_h+1)Q=Db P, D=-i d_y, Db=i d_y
print('5. wall: residual of (2.6)  %.1e'%e)
for y,h,z in ((8.,3.,om),(-8.,3.,om.conjugate()),(8.,-3.,om),(-8.,-3.,om.conjugate())):
    P,Q=wall(y,h); print('   y=%+.0f h=%+.0f: |P|e^-h=%.6f |Q|e^h=%.6f  Q P e^0 / conj zeta = %.6f%+.6fj   (e^-r=%.1e)'%(y,h,abs(P)*np.exp(-h),abs(Q)*np.exp(h),(Q*np.conj(P)/np.conj(z)).real,(Q*np.conj(P)/np.conj(z)).imag,np.exp(-np.hypot(y,h))))
a_=30.; c1=-np.sqrt(3)/2
T=lambda y,h:(a_**-2*c1*np.exp(h)/np.hypot(y,np.exp(h)/a_), 1j*c1*np.exp(-h)*(y/np.hypot(y,np.exp(h)/a_)-np.sign(y)))
e=0
for y,h in ((.7,3.),(-1.3,4.),(2.,2.),(-.1,3.4)):
    P,Q=T(y,h); d=lambda i,a,b:(T(y+a*H,h+b*H)[i]-T(y-a*H,h-b*H)[i])/(2*H); m=np.exp(2*h)/a_**2
    e=max(e,abs(d(0,0,1)-P+m*(-1j)*d(1,1,0))/abs(P),abs(d(1,0,1)+Q-1j*d(0,1,0))/abs(Q))
q=T(1e-9,3.)[1]-T(-1e-9,3.)[1]+(np.conj(om)-om)*np.exp(-3.)
print('   T_+: relative residual with m = e^{2t}: %.1e ; jump of vacuum + T_+ at y=0: %.1e'%(e,abs(q)))
