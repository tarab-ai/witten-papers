# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""FLOATING POINT, NOT RIGOROUS.  The linearisation at the numerical N (../local-model/solution_K18.npz) in an orthonormal frame of the normal
bundle that is transported along t and is equivariant up to constant matrices; so the space of normal fields has a constant dimension.
 python fibre.py crit K nq : the fibrewise criterion of proof.md, Theorem 5, on S (weight gamma) and on S' (weight -2-gamma), with Z = symmetric part
 python fibre.py flow K nq : the path of ../local-model/spectral_flow.py again; rates of the slice operators."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='2'
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../local-model'))
from ends import *
import scipy.linalg as sl
from numpy.polynomial import legendre as Lg
d=np.load(str(__import__('pathlib').Path(__file__).resolve().parent / '../local-model/solution_K18.npz'),allow_pickle=False); KS,t0,t1=int(d['K']),float(d['t0']),float(d['t1']); X=d['x']
deg=3; ne=(len(X)-1)//deg; grade=3; m=ne-2*grade; e=np.linspace(t0,t1,m+1); H=e[1]-e[0]
ed=np.concatenate([[t0],t0+H*2.**-np.arange(grade,0,-1),e[1:-1],t1-H*2.**-np.arange(1,grade+1),[t1]])
c=np.zeros(deg+1); c[-1]=1; xi=(np.concatenate([[-1.],np.sort(Lg.legroots(Lg.legder(c)).real),[1.]])+1)/2
Ci=np.linalg.inv(np.vander(xi,increasing=True))
def coef(t):
    k=min(max(int(np.searchsorted(ed,t,side='right'))-1,0),ne-1); h=ed[k+1]-ed[k]; s=(t-ed[k])/h; Y=X[k*deg:k*deg+deg+1]
    P=s**np.arange(deg+1); D=np.concatenate([[0],np.arange(1,deg+1)*s**np.arange(deg)])/h; return (P@Ci)@Y,(D@Ci)@Y
class Grid:                                              # full torus grid nq x nq
    def __init__(s,K,nq):
        s.nq=nq; g=2*np.pi*np.arange(nq)/nq; A,B=np.meshgrid(g,g,indexing='ij'); s.a,s.b=A.ravel(),B.ravel(); s.bs=Basis(KS,3)
        s.B0,s.Ba,s.Bb=s.bs.evalmat(s.a,s.b); s.K=K
def ortho(V):                                            # polar orthonormalisation, V (N,7,4)
    S=np.einsum('nki,nkj->nij',V,V); e,Q=np.linalg.eigh(S); return V@(Q*(e**-.5)[:,None,:])@np.swapaxes(Q,1,2)
def tangproj(Ft,Fa,Fb):
    Q=np.linalg.qr(np.stack([Ft,Fa,Fb],2))[0]; return Q@np.swapaxes(Q,1,2)
Jm=np.zeros((7,7))
for k in range(3): Jm[2*k+1,2*k]=1; Jm[2*k,2*k+1]=-1
class Fib:
    def __init__(s,K,nq):
        s.g=g=Grid(K,nq); s.t=t0+.02; s.set(s.t); N=nq*nq
        X_=cone(g.a,g.b); c_=-g.a-g.b; T=np.exp(1j*np.stack([g.a,g.b,c_],-1))
        def v(t): return np.stack([t[:,0].real,t[:,0].imag,t[:,1].real,t[:,1].imag,t[:,2].real,t[:,2].imag,0*g.a],-1)
        U=v(1j*T*np.array([1,-1,0]))/np.sqrt(2); W=v(1j*T*np.array([1,1,-2]))/np.sqrt(6); R=v(T)/np.sqrt(3)
        F0=np.stack([R@Jm.T,U@Jm.T,W@Jm.T,np.tile(np.eye(7)[6],(N,1))],2)
        s.fr=ortho(F0-s.TP@F0); s.basis(K)
    def set(s,t):
        y,yt=coef(t); g=s.g; s.Ft=g.B0@(y+yt); s.Fa=g.Ba@y; s.Fb=g.Bb@y; s.Y=g.B0@y; s.TP=tangproj(s.Ft,s.Fa,s.Fb); s.t=t
    def move(s,t,h=.01):
        n=max(1,int(np.ceil(abs(t-s.t)/h-1e-9))); 
        for q in np.linspace(s.t,t,n+1)[1:]: s.set(q); s.fr=ortho(s.fr-s.TP@s.fr)
    def basis(s,K,cls=1):
        """trigonometric polynomials d: T^2 -> R^4 with sum d_i N_i in the symmetric class (frame equivariant up to constant matrices)"""
        nq=s.g.nq; R=int(1.2*K)+1; ks=[(m,n) for m in range(-R,R+1) for n in range(-R,R+1) if m*m-m*n+n*n<=K*K+1e-9]
        ks=[k for k in ks if k>(0,0) or k==(0,0)]; a,b=s.g.a,s.g.b
        F=np.stack([np.ones(len(a))]+[np.sqrt(2)*f(m*a+n*b) for m,n in ks if (m,n)!=(0,0) for f in (np.cos,np.sin)],1)
        dF=lambda q:np.stack([0*a]+[np.sqrt(2)*sg*(m,n)[q]*f(m*a+n*b) for m,n in ks if (m,n)!=(0,0) for f,sg in ((np.sin,-1),(np.cos,1))],1)
        s.F,s.Da,s.Db=F,dF(0),dF(1); nf=F.shape[1]
        idx=lambda i,j:(i%nq)*nq+j%nq; I=np.arange(nq*nq); i,j=I//nq,I%nq
        def lin(f):
            M=np.zeros((7,7))
            for k in range(7): x=np.eye(7)[k]; t,h=f(x[0:6:2]+1j*x[1:6:2],x[6]); M[:,k]=[t[0].real,t[0].imag,t[1].real,t[1].imag,t[2].real,t[2].imag,h]
            return M
        G=[(lin(lambda t,h:(t[[1,2,0]],h)),idx(j,-i-j)),(lin(lambda t,h:(om3*t,h)),idx(i+nq//3,j+nq//3)),(lin(lambda t,h:(t[[1,0,2]],-h)),idx(j,i)),(lin(lambda t,h:(np.conj(t),-h)),idx(-i,-j))]
        # condition: nu(g theta) = M nu(theta), projections commute
        Fi=F.T/len(a); P=None; tot=np.eye(4*nf)
        for M,p in G:
            C=np.einsum('nki,kl,nlj->nij',s.fr[p],M,s.fr); C0=C.mean(0); assert abs(C-C0).max()<1e-3,abs(C-C0).max()
            # d(g th) = C0 d(th):  Q: d -> C0^-1 d(g .)
            S=Fi@F[p]                                     # f_j(g th) = sum f_i S_ij
            Q=np.kron(np.round(np.linalg.inv(C0),6),S); q=np.eye(4*nf); A=None; r=3 if M is G[0][0] or M is G[1][0] else 2
            if M is G[2][0]: A=np.eye(4*nf)+cls*Q
            else:
                A=np.eye(4*nf); q=np.eye(4*nf)
                for _ in range(r-1): q=q@Q; A=A+q
            tot=(A/r)@tot
        U,sv,_=np.linalg.svd(tot); k=int((sv>.5).sum()); s.S=U[:,:k].reshape(4,nf,k); s.dim=k; s.sv=sv[max(0,k-1):k+1]
        s.D=[np.einsum('nf,ifk->nik',E,s.S) for E in (s.F,s.Da,s.Db)]    # values (N,4,k)
    def forms(s):
        """G = Gram matrix of <,> with weight area_ab^2/area ; GA = <d, A d'>, A d = M1^-1 (M_a d_a + M_b d_b + M_0 d); solutions: d_t = -A d (d = relative displacement)"""
        fr=s.fr; Ft,Fa,Fb=s.Ft,s.Fa,s.Fb; pr=lambda S:np.einsum('nki,nkl,nlj->nij',fr,S,fr)
        M1=pr(S3(Fa,Fb)); Ma=pr(S3(Fb,Ft)); Mb=pr(S3(Ft,Fa)); g=s.g
        # derivatives of the frame along a and b (spectral)
        nq=g.nq; k=np.fft.fftfreq(nq,1/nq); k=np.where(abs(k)==nq/2,0,k); f=fr.reshape(nq,nq,7,4); h=np.fft.fft2(f,axes=(0,1))
        fa=np.fft.ifft2(1j*k[:,None,None,None]*h,axes=(0,1)).real.reshape(-1,7,4); fb=np.fft.ifft2(1j*k[None,:,None,None]*h,axes=(0,1)).real.reshape(-1,7,4)
        M0=M1+np.einsum('nki,nkl,nlj->nij',fr,S3(Fb,Ft),fa)+np.einsum('nki,nkl,nlj->nij',fr,S3(Ft,Fa),fb)
        ar=np.sqrt(np.linalg.det(np.einsum('nik,njk->nij',np.stack([Ft,Fa,Fb],1),np.stack([Ft,Fa,Fb],1))))
        aab=np.sqrt((Fa**2).sum(1)*(Fb**2).sum(1)-(Fa*Fb).sum(1)**2); w=1/ar/len(ar); D0,Da,Db=s.D
        E1=M1@D0; E0=Ma@Da+Mb@Db+M0@D0
        G=np.einsum('nik,nil,n->kl',E1,E1,w); GA=np.einsum('nik,nil,n->kl',E1,E0,w); AA=np.einsum('nik,nil,n->kl',E0,E0,w); s.chk=(np.abs(np.einsum('nki,nkj->nij',M1,M1)/(aab**2)[:,None,None]-np.eye(4)).max())
        return G,GA,AA
if __name__=="__main__" and sys.argv[1]=="crit":
    K=int(sys.argv[2]); nq=int(sys.argv[3]); T=[-4.8,-4,-3,-2.5,-2,-1.5,-1.25,-1,-.75,-.5,-.25,0,.25,.5,.75,1,1.25,1.5,2,2.5,3,3.5,4,4.5,5,5.5]; h=.02
    sig=lambda t,a,b:.5*(1-np.tanh((t-a)/b)); dsig=lambda t,a,b:-.5/np.cosh((t-a)/b)**2/b
    W={'-1':(lambda t:-1.,lambda t:0.)}
    for a,b in ((-.5,2.),(-1.,2.),(0.,2.5)): W[f'1.25->-.15 ({a},{b})']=(lambda t,a=a,b=b:-.15+1.4*sig(t,a,b),lambda t,a=a,b=b:1.4*dsig(t,a,b))
    f={}
    for cls in (1,-1):
        F_=Fib(K,nq); F_.basis(K,cls); f[cls]=F_; print('class',cls,'dim',F_.dim,F_.sv)
    res={}
    def crit(F0,F1,F2,g,gd):
        G1,B1,_=F0; G,GA,_=F1; G2,B2,_=F2; sy=lambda M:(M+M.T)/2
        Z=sy(GA)+(g-1)*G; Zd=(sy(B2)-sy(B1)+(g-1)*(G2-G1))/(2*h)+gd*G; B=np.linalg.solve(G,GA)+(g-1)*np.eye(len(G)); C=B.T@Z+Z@B-Z@np.linalg.solve(G,Z)-Zd
        return sl.eigh(sy(C),G,eigvals_only=True)[0]
    mn={}
    for t in T:
        FF={}
        for cls in (1,-1):
            L=[]
            for q in (t-h,t,t+h): f[cls].move(q); L.append(f[cls].forms())
            FF[cls]=L
        out=[]
        for k,(g,gd) in W.items():
            a=crit(*FF[1],g(t),gd(t)); b=crit(*FF[-1],-2-g(t),-gd(t)); out.append(f'{a:6.3f} {b:6.3f} |'); mn[k]=min(mn.get(k,(9,9))[0],a),min(mn.get(k,(9,9))[1],b)
        print(f't={t:5.2f}',*out,flush=True)
    print('minima',{k:(round(float(a),3),round(float(b),3)) for k,(a,b) in mn.items()})
if __name__=="__main__" and sys.argv[1]=="flow":
    K=int(sys.argv[2]); nq=int(sys.argv[3]); bs=Basis(18,45)
    yc=bs.fit(cone(bs.pa,bs.pb))[0]; ym=bs.fit(np.eye(7)[6]*mfun(bs.pa,bs.pb)[:,None])[0]; z,h=cover(bs.pa,bs.pb,1,0); n=bs.fit(from_zvwh(z,0*z,0*z,h))[0]
    U,A1,A0=psi_mode(bs,n); lam,x,sv=ls_rate(A1,A0,.57); ps=U@x; zc,vc,wc,_=zvwh(cone(bs.pa,bs.pb)); yz=bs.fit(from_zvwh(zc,0*zc,0*zc,0*bs.pa))[0]; yu=yc-yz; ps/=np.sqrt(((bs.B0@ps)**2).sum(1)@bs.wq)
    def core(y): B=bs.evalmat(np.array([0.]),np.array([0.])); z,v,w,h=zvwh(B[1]@y); return v[0],np.conj(w[0])
    ps*=np.sign((np.conj(core(yc)[0])*core(ps)[0]+np.conj(core(yc)[1])*core(ps)[1]).real)
    path=[]
    def pt(s):
        if s<=1: return yc+s*.35*ym
        if s<=2: q=s-1; return (1-q)*(yz+.35*ym)+q*n+yu*(1-q)+q*.8*ps
        e=.8*np.exp(-(s-2)); return n+e*ps
    coef=lambda t:(pt(t),0*yc); t0=-.02
    f=Fib(K,nq); f.basis(K,1); print('dim',f.dim)
    for s in list(np.arange(0,2.01,.1))+[2.25,2.5,2.75,3,3.5,4,4.5]:
        f.move(max(s,1e-9)); G,GA,_=f.forms(); ev=1-np.linalg.eigvals(np.linalg.solve(G,GA)); ev=np.sort(ev.real); print(f'{s:.2f}',f.dim,np.round(ev[(ev>-5.2)&(ev<4.6)],2),'below -1/2:',int((ev<-.5).sum()))
