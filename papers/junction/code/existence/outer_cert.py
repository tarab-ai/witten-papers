# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS: the one inequality (*) of proof2.md, Section 2, at the largest slope eps0 = eps(T2), on the classes S (gam = -.15) and S' (gam = -1.85):
   (1-k) <G^{-1} Sig w, Sig w> + 2 gam <Sig w,w> + gam^2 m^2 |w|^2  >=  c <G w,w> + c0 |w~|^2 + ca a0 |grad d|^2 ,   w = W d, G = m^2 + eps0^2 B.
In a smooth frame N (explicit trigonometric polynomial) all the forms are POLYNOMIALS in n, psi and first derivatives (Lemma 2.4):
   Sig# = W^T Sig W, m^2 W^T W, W^T B W; only the inverse of the 4x4 matrix G# = W^T G W is needed.   Certification: mid_cert.certify, one cell, P = 0.
With x = eps0^2 b/(m^2+eps0^2 b) the terms  d1 x^2 m^2 |w|^2 + d2 x^2 |w~|^2  may be added on the right.
usage: python outer_cert.py T2 M K1 K2 k c c0 ca d1 d2 [float]"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mid_cert import *
from base import PHI
LAMR=(0.569700624216,8e-12)                                 # lam in [0.56970062420829, 0.56970062422346] (profile.out)
EPS=.40925
PHN=[(i,j,k,float(round(PHI[i,j,k]))) for i,j,k in np.argwhere(abs(PHI)>1e-12)]
Hor=np.zeros((7,7)); Hor[6,6]=1
for a_ in range(3):
    for b_ in range(3): Hor[2*a_,2*b_]=Hor[2*a_+1,2*b_+1]=1/3
Ver=np.eye(7)-Hor
VVol=np.einsum('ijkl,ia,jb,kc,ld->abcd',PSI,Ver,Ver,Ver,Ver); FL=PSI-VVol; NF=[(i,j,k,l,float(FL[i,j,k,l])) for i,j,k,l in np.argwhere(abs(FL)>1e-12)]
def supn(m):
    """entrywise bound of sup |m| over the torus (P = 0): the smaller of the l^1 norm and  grid maximum / cos^2(pi D/L)  (Ehlich-Zeller; D = degree of the centre) + rho"""
    X=m.X; a=abs(m.c[:,:,0]).max((0,1)); D=max([0]+[int(X.ring[a>1e-13*a.max()].max())]) if a.max()>0 else 0; low=(abs(m.c[:,:,0])*(X.ring>D)).sum((-1,-2)); z=1/np.cos(np.pi*D/X.L)**2
    return np.minimum(m.norm(),((abs(m.v[:,:,0]).max((-1,-2))+1e-12*m.norm()+low)*z+low+m.rho)*UP)
class DM:
    """matrix function = exact expression in the enclosed data;  m: ball (Mat) of the value at the CENTRES of the data, er: entrywise sup bound of the change
    when the centres are replaced by the true n, psi, lam"""
    __slots__=('m','er','_s')
    def __init__(s,m,er=0.): s.m=m; s.er=np.broadcast_to(np.asarray(er,float),m.c.shape[:2]).copy(); s._s=None
    @property
    def s(s):
        if s._s is None: s._s=supn(s.m)
        return s._s
    @property
    def T(s): return DM(s.m.T,s.er.T)
    @property
    def c(s): return s.m.c
    @property
    def v(s): return s.m.v
    @property
    def rho(s): return s.m.rho+s.er
    def __neg__(s): return DM(-s.m,s.er)
    def __add__(s,o): return DM(s.m+o.m,(s.er+o.er)*UP)
    def __sub__(s,o): return DM(s.m-o.m,(s.er+o.er)*UP)
    def __matmul__(s,o): return DM(s.m@o.m,(s.s@o.er+s.er@o.s+s.er@o.er)*UP if (s.er.any() or o.er.any()) else 0.)
    def scale(s,x): return DM(s.m.scale(x),abs(x)*s.er*UP)
    def mulf(s,f): return DM(s.m.mulf(f.m),(s.s*f.er[0,0]+s.er*f.s[0,0]+s.er*f.er[0,0])*UP)
def scal(m,x,r=0.): e=m.scale(x); return DM(e.m,(e.er+r*m.s)*UP) if r else e
def const(X,A): c=np.zeros(A.shape+(X.P+1,X.n,X.n),complex); c[:,:,0,X.M,X.M]=A; return DM(Mat(X,c,1e-16*abs(A)))
def cross(u):                                                 # matrix of  w -> - u x w  (on vertical w : c(u))
    X=u.m.X; c=np.zeros((7,7)+u.c.shape[2:],complex); r=np.zeros((7,7)); q=np.zeros((7,7))
    for i,j,k,g in PHN: c[k,j]-=g*u.c[i,0]; r[k,j]+=u.m.rho[i,0]; q[k,j]+=u.er[i,0]
    return DM(Mat(X,c,r),q)
def S3F(B,C):                                                 # S_{li} = FL_{ijkl} B_j C_k
    W=B@C.T; X=B.m.X; c=np.zeros((7,7)+W.c.shape[2:],complex); r=np.zeros((7,7)); q=np.zeros((7,7))
    for i,j,k,l,g in NF: c[l,i]+=g*W.c[j,k]; r[l,i]+=abs(g)*W.m.rho[j,k]; q[l,i]+=abs(g)*W.er[j,k]
    return DM(Mat(X,c,r*UP+1e-14*abs(c).sum((-1,-2,-3))),q*UP)
def jets(X,name='outer_data48.npz'):
    """n and psi (7-vectors) with derivatives in the orthonormal conformal coordinates: centres (exact) and sup bounds of the errors"""
    o=np.load(SCR+name); M=int(o['M']); d=float(o['dele']); m1=X.M; r=np.arange(-M,M+1); a,b=np.meshgrid(r,r,indexing='ij'); s3=np.sqrt(3); w=np.exp(2j*np.pi/3); cf=lambda c:np.conj(c[::-1,::-1])
    def seven(z,v,h,rad):
        ww=cf(v[::-1,::-1]); T=[(z+v+ww)/s3,(z+w*v+ww/w)/s3,(z+v/w+w*ww)/s3]; out=[]
        for t in T: out+=[(t+cf(t))/2,(t-cf(t))/2j]
        c=np.array(out+[(h+cf(h))/2]); keep=(np.maximum(abs(a),abs(b))<=min(m1,44))&(abs(c).max(0)>1e-15); wt=np.exp(d*np.sqrt(a*a-a*b+b*b)); f=np.full((7,),rad*UP)+(abs(c)*wt*~keep).sum((-1,-2))*UP+1e-15*(abs(c)*wt).sum((-1,-2)); return c*keep,f
    res=[]
    for c,f in (seven(o['z'],0*o['vb'],-o['h'],float(o['rz']+o['rh'])),seven(0*o['z'],o['vb'],0*o['h'],2*float(o['rvb']))):
        def mk(k,al=None):
            fac=1. if al is None else 1/(np.e*d)*UP; g=c*k; q=min(M,m1); C=np.zeros((7,1,X.P+1,X.n,X.n),complex); C[:,0,0,m1-q:m1+q+1,m1-q:m1+q+1]=g[:,M-q:M+q+1,M-q:M+q+1]; return DM(Mat(X,C,0.),(f*fac)[:,None]+8*U*abs(g).sum((-1,-2))[:,None])
        res.append((mk(1.),mk(1j*(a-b/2),1),mk(1j*(s3/2*b),2)))   # |a-b/2|, |sqrt3 b/2| <= |k|
    return res
def frame(X,T2,D):
    k=int(np.argmin(abs(D.T-T2))); assert abs(D.T[k]-T2)<1e-9; N=Data.pack([D.N[k]],X); N=Mat(X,N.c,0.); return DM(N),DM(N.d(0)-N.d(1).scale(.5)),DM(N.d(1).scale(np.sqrt(.75)))
def eye(X,n): return DM(Mat.eye(X,n))
def model(X,T2,D,eps=None):
    """balls of S^1, S^2, Y (Sig# d = S^al d_al d + Y d), mWW = m^2 W^T W, G#, w~"""
    lam,dl=LAMR; e=EPS*np.exp((lam-1)*T2) if eps is None else eps; (n,n1,n2),(p,p1,p2)=jets(X); N,N1,N2=frame(X,T2,D); H,V=const(X,Hor),const(X,Ver); I=eye(X,4)
    lp=lambda m,x:scal(m,lam*x,dl*abs(x)); Nh,Nv=H@N,V@N; X1,X2,tau=n1.T@N,n2.T@N,n.T@N; m2=n1.T@n1; Jm=cross(n)@V; Jp=Jm@p; Jp1,Jp2=Jm@p1,Jm@p2; Xt=Nh-n@tau
    ph=np.zeros((7,7,7)); 
    for i,j,k,g in PHN: ph[i,j,k]=g
    def cX(v):                                                # columns  c(X_c) v = - X_c x v  = + v x X_c
        return (-cross(v))@Xt
    Ns=H@(cross(n)@Nh)+Jm@Nv
    Ns=Ns-lp((-cross(p))@Nh,e)              # c(N_h) psi = - N_h x psi = psi x N_h
    Ft=n+lp(p,e); F1,F2=n1+p1.scale(e),n2+p2.scale(e); NsT=Ns.T; Sa=S3F(F2,Ft); Sb=S3F(Ft,F1)                             # FL(x,F2,Ft,V) = FL(Ft,x,F2,V) ; FL(x,Ft,F1,V) = FL(Ft,F1,x,V)
    S1=NsT@(Sa@N); S2=NsT@(Sb@N)
    R0=p1@X1+p2@X2; pt=p@tau; pp=p.T@p; Rm=R0+lp((pt).mulf(m2),1.)
    th=cross(n1)@cX(p1)+cross(n2)@cX(p2); u=p1-Jp2; XX=Xt.T@Xt; cJ=cX(Jp); cr_=th.T@cJ; c1=lp(lp(eye(X,1),1.),1.)
    H2=XX.mulf(u.T@u).scale(.25)-lp(cr_+cr_.T,.25)+XX.mulf(m2@pp@c1).scale(.25)
    q_=R0.T@pt; RR=H2+lp(q_+q_.T,1.)+(tau.T@tau).mulf(m2@pp@c1)                                                          # R^T R / m^2
    c_=Rm.T@Nv; mWW=(Nv.T@Nv).mulf(m2)-(c_+c_.T).scale(e)+RR.scale(e*e); HH=c_.T.scale(e)-RR.scale(e*e)                  # HH = m^2 W^T (Nv - W)
    Y=NsT@(Sa@N1)+NsT@(Sb@N2)+scal(HH,lam-1,dl)
    chi=(p1-Jp2).scale(.5); Jc=Jm@chi; b=chi.T@chi; Wt=Nv-lp(cJ.scale(.5)+pt,e); y1,y2=chi.T@Wt,Jc.T@Wt; WBW=(Wt.T@Wt).mulf(b)-y1.T@y1-y2.T@y2
    return dict(S=[S1-S2.scale(np.sqrt(1/3)),S2.scale(2/np.sqrt(3))] if False else [S1,S2.scale(np.sqrt(.75))-S1.scale(.5)],Y=Y,mWW=mWW,G=mWW+WBW.scale(e*e),WW=Wt.T@Wt,m2=m2,b=b,eps=e,Ns=Ns,N=N,p=p,n=n,chi=chi,Jc=Jc)
def embed(o,X):
    """the same elements in a larger box; x2 = xh^2 is computed there"""
    def em(q):
        if not isinstance(q,DM): return q
        M0=q.m.X.M; c=np.zeros(q.c.shape[:2]+(X.P+1,X.n,X.n),complex); k=slice(X.M-M0,X.M+M0+1); c[...,k,k]=q.c; return DM(Mat(X,c,q.m.rho),q.er)
    r={k:([em(a) for a in v] if isinstance(v,list) else em(v)) for k,v in o.items()}; m2,b,e=r['m2'],r['b'],r['eps']
    # x = eps^2 b/(m^2+eps^2 b): explicit polynomial xh, |x - xh| <= sup|(m^2+eps^2 b) xh - eps^2 b| / min(m^2+eps^2 b) =: dx  (gmin: lower bound of outer_const.py)
    g_=m2+b.scale(e*e); v=(e*e*b.v/g_.v)[0,0]; xh=DM(Mat(X,((lambda c:(c+np.conj(c[...,::-1,::-1]))/2)(X.coef(v)))[None,None],0.)); dx=(supn((g_@xh-b.scale(e*e)).m)+(g_@xh-b.scale(e*e)).er)[0,0]/(2.29*e*e)*UP; x2=xh@xh
    r.update(x2=x2,dx=dx); return r
def form(o,gam,k,c,c0,ca,X,d1=0.,d2=0.):
    """coefficients of a LOWER bound of the left side minus the right side: for every explicit polynomial A^ ,
       <G^{-1} s,s> >= 2 <A^ d,s> - <G A^ d,A^ d> ,  s = Sig# d ;  A^ = trial for G#^{-1} Sig# (no inverse is enclosed).   err: sup bounds of the data errors"""
    S,Y=o['S'],o['Y']; I=eye(X,4); f=1-k; mm=np.array([[1,-.5],[-.5,1]])*A0_*ca; Gv=np.linalg.inv(np.moveaxis(o['G'].v[:,:,0],(0,1),(-2,-1)))
    def tri(m): v=np.einsum('xyij,jkxy->ikxy',Gv,m.v[:,:,0]); q=X.coef(v)[:,:,None]; q=(q+np.conj(q[...,::-1,::-1]))/2; return DM(Mat(X,q,0.))
    s=[S[0],S[1],Y]; A=o.setdefault('A',None) or [tri(m) for m in s]; o['A']=A; GA=[o['G']@a for a in A]; R=[s[i].scale(2.)-GA[i] for i in range(3)]; q=lambda i,j:(A[i].T@R[j]).scale(f)
    P=[[q(a,b)-I.scale(mm[a][b]) for b in (0,1)] for a in (0,1)]; b=[q(2,a)+q(a,2).T+S[a].scale(2*gam) for a in (0,1)]
    e=q(2,2)+Y.scale(2*gam)+o['mWW'].scale(gam*gam)-o['G'].scale(c)-o['WW'].scale(c0); ex=0.
    if d1 or d2: e=e-o['mWW'].mulf(o['x2']).scale(d1)-o['WW'].mulf(o['x2']).scale(d2); dx=o['dx']; ex=(2*dx+dx*dx)*(d1*opn(supn(o['mWW'].m))+d2*opn(supn(o['WW'].m)))
    e=(e+e.T).scale(.5); h=1.1548; er=np.array([h*h*sum(opn(P[i][j].er) for i in (0,1) for j in (0,1)),h*(opn(b[0].er)+opn(b[1].er)),opn(e.er)+ex])*UP
    P=[[p.m for p in r] for r in P]; b=[x.m for x in b]; e=e.m
    K_=(P[0][1].c-np.swapaxes(P[0][1].c,0,1)-P[1][0].c+np.swapaxes(P[1][0].c,0,1))/4; K_=(K_-np.swapaxes(K_,0,1))/2*(X.N<=KQ*KQ); K_=(K_+np.conj(K_[...,::-1,::-1]))/2; Kx=Mat(X,K_,0.)
    P[0][1]=P[0][1]-Kx; P[1][0]=P[1][0]+Kx; b[1]=b[1]-Kx.d(0); b[0]=b[0]+Kx.d(1)
    return P,b,e,er
if __name__=='__main__':
    T2=float(sys.argv[1]); M,K1,K2=[int(x) for x in sys.argv[2:5]]; k,c,c0,ca,d1,d2=[float(x) for x in sys.argv[5:11]]; fl=len(sys.argv)>11; D=load('mid_final.npz'); Mat.strict=not fl; X=Ctx(M,0); t0=time.time(); o=embed(model(Ctx(min(M,60),0,L=300),T2,D),X)
    print('T2 %.4f eps0 %.6f  M %d K1 %d K2 %d'%(T2,o['eps'],M,K1,K2),' radii S %.1e Y %.1e mWW %.1e G %.1e  %.0fs'%(opn(o['S'][0].rho),opn(o['Y'].rho),opn(o['mWW'].rho),opn(o['G'].rho),time.time()-t0),flush=True)
    s=lambda m:np.sqrt((abs(m.v)**2).sum((0,1))).max(); print('float checks: S + S^T %.1e, G# eigenvalue min %.5f, m^2+eps^2 b min %.5f'%(s(o['S'][0]+o['S'][0].T),np.linalg.eigvalsh(np.moveaxis(o['G'].v[:,:,0],(0,1),(-2,-1))).min(),(o['m2'].v+o['eps']**2*o['b'].v).min()))
    for cls,gam in [q for q in ((1,-.15),(-1,-1.85)) if str(q[0]) in os.environ.get('CLS','1,-1').split(',')]:
        P,b,e,er=form(o,gam,k,c,c0,ca,X,d1,d2); L=Cls(D.C,K1,cls); L.K=K1
        if fl:
            W=lambda c_:assemble(X,c_,L,L); co=dict(P=[[P[a][c_].c[:,:,0] for c_ in (0,1)] for a in (0,1)],b=[b[a].c[:,:,0] for a in (0,1)],e=e.c[:,:,0]); Q=W(co); z=np.zeros_like(co['e']); zz=[[z,z],[z,z]]
            Gm=W(dict(P=zz,b=[z,z],e=o['G'].c[:,:,0])); Wm=W(dict(P=zz,b=[z,z],e=o['WW'].c[:,:,0])); P2,b2,e2,_=form(o,0.,0.,0.,0.,0.,X); Xm=W(dict(P=zz,b=[z,z],e=o['mWW'].mulf(o['x2']).c[:,:,0])); Xw=W(dict(P=zz,b=[z,z],e=o['WW'].mulf(o['x2']).c[:,:,0])); Km=W(dict(P=[[P2[a][c_].c[:,:,0] for c_ in (0,1)] for a in (0,1)],b=[b2[a].c[:,:,0] for a in (0,1)],e=e2.c[:,:,0]))
            I_=np.eye(4)[:,:,None,None]*(X.N==0); mm=np.array([[1,-.5],[-.5,1]]); Dm=W(dict(P=[[mm[a][c_]*I_ for c_ in (0,1)] for a in (0,1)],b=[z,z],e=z+0j)); g=lambda R:sl.eigh((Q+Q.T)/2,(R+R.T)/2+1e-9*np.eye(len(Q)),eigvals_only=True)[0]
            print('class',cls,'data errors %.1e %.1e %.1e'%tuple(er),'  Q/G# %.4f  Q/kin %.4f  Q/|w~|^2 %.4f  Q/|grad d|^2 %.4f  Q/(sum) %.4f  Q/(x^2 m^2|w|^2) %.3g  Q/(x^2|w~|^2) %.3g'%(g(Gm),g(Km),g(Wm),g(Dm),g(Gm+Km+Wm+Dm),g(Xm),g(Xw)),flush=True)
        else:
            R=Cls(D.C,K2,cls,Kmin=K1); R.K=K2
            try: r=certify(X,P,b,e,er,L,R); print('class',cls,'k %.3f c %.3f c0 %.3f ca %.3f d1 %.2f d2 %.2f : certified margin %.4f (tail %s)  %.0fs'%(k,c,c0,ca,d1,d2,r[0],' '.join('%.2g'%x for x in r[1]),time.time()-t0),flush=True)
            except AssertionError as ex: print('class',cls,'NOT certified',ex.args[0],'data errors',er,'%.0fs'%(time.time()-t0),flush=True)
