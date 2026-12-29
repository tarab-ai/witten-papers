# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""Common tools for the local model.  R^7 = C^3 (t1,t2,t3) + R_h, points stored as (Re t1,Im t1,...,Im t3,h).
z = (t1+t2+t3)/s3, v = (t1+w^-1 t2+w t3)/s3, w_ = (t1+w t2+w^-1 t3)/s3, w = e^{2 pi i/3}.
phi = dh^om + Re dt1dt2dt3, psi = *phi.  A map F: R x T^2 -> R^7 is associative iff psi(F_t,F_a,F_b,.) = 0.
Torus coordinates (a,b), c = -a-b; cone = rho (e^{ia},e^{ib},e^{ic})/s3.  Symmetric class (group of order 36):
  t1 = sum c_k e^{ik.th}, c_k real, k = (m,n), m+n = 1 mod 3, invariant under b<->c;  t2(a,b,c) = t1(b,c,a), t3 = t1(c,a,b);
  h = sum d_k sin(k.th), m+n = 0 mod 3, antisymmetric under permutations of (a,b,c).
Truncation |k|^2 = m^2-mn+n^2 <= K^2 (invariant)."""
import numpy as np, itertools, scipy.linalg as sl
om3=np.exp(2j*np.pi/3); s3=np.sqrt(3.)
def perm_sign(p): return round(np.linalg.det(np.eye(len(p))[list(p)]))
def forms():
    e=np.eye(7,dtype=complex); d=[e[2*k]+1j*e[2*k+1] for k in range(3)]; h=e[6]
    def w(*f):
        out=np.zeros((7,)*len(f),complex)
        for p in itertools.permutations(range(len(f))):
            t=f[p[0]]
            for q in p[1:]: t=np.multiply.outer(t,f[q])
            out+=perm_sign(p)*t
        return out
    phi=(sum(w(h,e[2*k],e[2*k+1]) for k in range(3))+w(*d)).real
    vol=np.zeros((7,)*7)
    for p in itertools.permutations(range(7)): vol[p]=perm_sign(p)
    psi=np.einsum('abc,abcdefg->defg',phi,vol)/6
    return phi,psi
PHI,PSI=forms()
_nz=[(i,j,k,l,PSI[i,j,k,l]) for i,j,k,l in np.argwhere(abs(PSI)>1e-12)]
def S3(B,C):                                              # matrix S_{li} = psi_{ijkl} B_j C_k   (N,7,7)
    out=np.zeros((len(B),7,7))
    for i,j,k,l,s in _nz: out[:,l,i]+=s*B[:,j]*C[:,k]
    return out
def E3(A,B,C): return np.einsum('nli,ni->nl',S3(B,C),A)
def phi3(A,B,C): return np.einsum('ijk,ni,nj,nk->n',PHI,A,B,C)
class Basis:
    def __init__(s,K,nq):
        assert nq%3==0
        s.K,s.nq=K,nq; R=int(np.ceil(K*1.2))+1
        ks=[(m,n) for m in range(-R,R+1) for n in range(-R,R+1) if m*m-m*n+n*n<=K*K+1e-9]
        cl1=[k for k in ks if (k[0]+k[1])%3==1]; cl0=[k for k in ks if (k[0]+k[1])%3==0]
        sw=lambda k:(k[0]-k[1],-k[1])                     # b<->c
        rot=lambda k:(-k[1],k[0]-k[1])                    # character of (b,c,a): m b + n c = -n a + (m-n) b
        seen=set(); s.t1=[]
        for k in cl1:
            if k in seen: continue
            o=sorted({k,sw(k)}); seen|=set(o); s.t1.append(o)
        seen=set(); s.h=[]
        for k in cl0:
            if k in seen: continue
            orb={}; ok=True
            q=k; el=[]
            for _ in range(3): el.append((q,1)); el.append((sw(q),-1)); q=rot(q)
            el+=[((-m,-n),-g) for (m,n),g in el]          # sin(-x) = -sin x : coefficient of sin(k.th)
            # function f = sum g sin(q.th) ; combine on representatives
            co={}
            for (m,n),g in el:
                seen.add((m,n))
                r=(m,n) if (m,n)>(0,0) else (-m,-n); gg=g if (m,n)>(0,0) else -g
                co[r]=co.get(r,0)+gg
            co={r:g for r,g in co.items() if g!=0 and r!=(0,0)}
            if co: s.h.append(co)
        # quadrature points: orbits of the group on the nq x nq grid
        g=np.arange(nq); A,B=[x.ravel() for x in np.meshgrid(g,g,indexing='ij')]
        def img(a,b):
            c=-a-b; out=[]
            for p in itertools.permutations((a,b,c)):
                for e in (1,-1):
                    for zc in range(3): out.append(((e*p[0]+zc*nq//3)%nq)*nq+((e*p[1]+zc*nq//3)%nq))
            return np.array(out)
        rep=img(A,B).min(0); r,w=np.unique(rep,return_counts=True); s.wq=w/w.sum(); s.pa=2*np.pi*(r//nq)/nq; s.pb=2*np.pi*(r%nq)/nq
        s.N=len(r); s.d=len(s.t1)+len(s.h); s.n1=len(s.t1)
        s.B0,s.Ba,s.Bb=s.evalmat(s.pa,s.pb)
        full=np.arange(nq*nq); s.norm=None
    def evalmat(s,a,b):
        N=len(a); out=np.zeros((3,N,7,s.d)); c=-a-b
        arg=[(a,b),(b,c),(c,a)]                           # t2(a,b,c)=t1(b,c,a), t3=t1(c,a,b)
        J=[((1,0),(0,1)),((0,1),(-1,-1)),((-1,-1),(1,0))] # derivative of the arguments with respect to (a,b)
        for i,o in enumerate(s.t1):
            nrm=1/np.sqrt(len(o))
            for m,n in o:
                for q in range(3):
                    f=nrm*np.exp(1j*(m*arg[q][0]+n*arg[q][1])); (xa,xb),(ya,yb)=J[q]
                    for r,g in ((0,f),(1,1j*(m*xa+n*ya)*f),(2,1j*(m*xb+n*yb)*f)): out[r,:,2*q,i]+=g.real; out[r,:,2*q+1,i]+=g.imag
        for i,co in enumerate(s.h):
            nrm=np.sqrt(6/sum(g*g for g in co.values()))
            for (m,n),g in co.items():
                x=m*a+n*b; j=s.n1+i
                out[0,:,6,j]+=nrm*g*np.sin(x); out[1,:,6,j]+=nrm*g*m*np.cos(x); out[2,:,6,j]+=nrm*g*n*np.cos(x)
        return out                                        # L2 norm (mean over the torus) of every basis element: |t1|^2+|t2|^2+|t3|^2 = 3, h^2 = 3
    def fit(s,F):                                         # least-squares coefficients of values F (N,7)
        W=np.sqrt(s.wq)[:,None,None]; M=(s.B0*W).reshape(-1,s.d); x,*_=np.linalg.lstsq(M,(F*W[:,:,0]).ravel(),rcond=None)
        return x,np.sqrt((((s.B0@x-F)**2).sum(1)*s.wq).sum())
def cone(a,b,h=0.): 
    c=-a-b; t=np.exp(1j*np.stack([a,b,c],-1))/s3; return np.stack([t[:,0].real,t[:,0].imag,t[:,1].real,t[:,1].imag,t[:,2].real,t[:,2].imag,0*a+h],-1)
def mfun(a,b): c=-a-b; return np.sin(a-b)+np.sin(b-c)+np.sin(c-a)
def zvwh(F):
    t=F[...,0:6:2]+1j*F[...,1:6:2]; z=t.sum(-1)/s3; v=(t[...,0]+t[...,1]/om3+t[...,2]*om3)/s3; w=(t[...,0]+t[...,1]*om3+t[...,2]/om3)/s3
    return z,v,w,F[...,6]
def from_zvwh(z,v,w,h):
    t=[(z+v+w)/s3,(z+om3*v+w/om3)/s3,(z+v/om3+om3*w)/s3]
    return np.stack([t[0].real,t[0].imag,t[1].real,t[1].imag,t[2].real,t[2].imag,h],-1)
# covering T^2 -> S^2 : w^3 = 1 + y^3, Weierstrass function with g2=0, g3=1728 (as in vertex_exponents.py)
L=2*1.5299540370571929/np.sqrt(12); tau=np.exp(1j*np.pi/3)
def _raw(z): return sum((np.pi/L)**2/np.sin(np.pi*(z+k*tau*L)/L)**2 for k in range(-12,13))
def _rawp(z): return sum(-2*(np.pi/L)**3*np.cos(np.pi*(z+k*tau*L)/L)/np.sin(np.pi*(z+k*tau*L)/L)**3 for k in range(-12,13))
_c0=sum(_raw(np.array(h*L)) for h in (0.5,tau/2,(1+tau)/2))/3
P_=lambda z:_raw(z)-_c0
W_=lambda z:(36+_rawp(z)/2)/(6*P_(z)); Y_=lambda z:-(36-_rawp(z)/2)/(6*P_(z))
def branch():
    for s in np.random.default_rng(1).uniform(0,1,(200,2)):
        q=(s[0]+s[1]*tau)*L
        for _ in range(60):
            d=(Y_(q+1e-6)-Y_(q-1e-6))/2e-6; st=Y_(q)/d; q=q-(st if abs(st)<.1 else .1*st/abs(st))
        if abs(Y_(q))<1e-8 and abs(W_(q)-1)<1e-6: return q
Z0=branch()
def cover(a,b,unit,conj):                                 # unit vector (z,h) in S^2
    zeta=(a+b*tau)*L/(2*np.pi); zeta=(np.conj(zeta) if conj else zeta)*unit
    zeta=zeta+1e-10*(1+.3j); u=W_(Z0+zeta); n=1+abs(u)**2; return 2*u/n,(abs(u)**2-1)/n
