# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""FLOATING POINT CONSTRUCTION of an accurate approximate solution on t0 <= t <= t1:  F = F_ref + N d,  F_ref, N: class Ref (from mid_final.npz and series.npz), d in the class S with |k| <= K,
polynomial of degree p in t on each element (Gauss collocation, Newton).  At t0 the components of rate <= -3 (cone) vanish, at t1 the components of
rate >= lam of the normal part of F - F_series.   usage: python solve_high.py K p t0 t1 newton_steps   [start.npz] ->  high_K.npz ;
RIGHT=high_K.npz ... -> high_left.npz (the cone end only) ; LEFT=high_K.npz ... -> high_right.npz (the last part with higher K, half elements in the transition TRANS=ta,tb)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from series import *
import mid_cert
class Ref:
    """C^1 reference: cubic Hermite interpolation (mean slopes) of F of mid_data20.npz and N of mid_final.npz; on 4 <= t <= 4.5 the same transition as in
    blend_data.py, but to the full series at infinity instead of F_psi; below the end of the cone part the linear continuation in e^t.   ref(t) -> F, F_t, N, N_t"""
    TA,TB=[float(x) for x in os.environ.get('TRANS','4,4.5').split(',')]      # transition F -> series (the two differ by a tangential shift, so it cannot be dropped)
    def __init__(s):
        D=s.D=mid_cert.load('mid_final.npz'); F20=Data('mid_data20.npz').F; q=(D.F.shape[-1]-F20.shape[-1])//2; F20=np.pad(F20,((0,0),(0,0),(q,q),(q,q))); F20=(F20+np.conj(F20[...,::-1,::-1]))/2; assert abs(F20[:3*mid_cert.KC+1]-D.F[:3*mid_cert.KC+1]).max()==0; D.F=F20; s.tc=D.ed[mid_cert.KC]; s.ed=D.ed; ne=len(D.ed)-1; dl=lambda Y,k,u:np.tensordot((np.arange(1,4)*u**np.arange(3))@D.Ci[1:],Y[3*k:3*k+4],1)/(D.ed[k+1]-D.ed[k]); s.v,s.s=[],[]
        for Y,Yc in ((D.F,D.Fc),(D.N,D.Nc)):
            sl=[]
            for k in range(ne+1): sl.append(Yc[1]-Yc[0] if k<=mid_cert.KC else (dl(Y,k-1,1.) if k==ne else (dl(Y,k-1,1.)+dl(Y,k,0.))/2))
            s.v.append(Y[::3]); s.s.append(np.array(sl))
        q=np.load(SCR+'series.npz'); s.f=q['f']; s.ms=(s.f.shape[-1]-1)//2
    def ser(s,t): e=EPS*np.exp((LAM-1)*t); return sum(e**j*f for j,f in enumerate(s.f)),sum((mu(j)-1)*e**j*f for j,f in enumerate(s.f))
    def __call__(s,t):
        D=s.D
        if t<s.tc: e=np.exp(t-s.tc); f=lambda Y:(Y[0]+e*(Y[1]-Y[0]),e*(Y[1]-Y[0])); return f(D.Fc)+f(D.Nc)
        k=min(max(int(np.searchsorted(s.ed,t+1e-12))-1,0),len(s.ed)-2); h=s.ed[k+1]-s.ed[k]; u=(t-s.ed[k])/h; H=[1-3*u*u+2*u**3,3*u*u-2*u**3,h*u*(1-u)**2,h*u*u*(u-1)]; dH=[(-6*u+6*u*u)/h,(6*u-6*u*u)/h,1-4*u+3*u*u,3*u*u-2*u]
        o=[]
        for v,sl in zip(s.v,s.s): o+=[sum(a*b for a,b in zip(w,(v[k],v[k+1],sl[k],sl[k+1]))) for w in (H,dH)]
        if t>s.TA:
            x=min((t-s.TA)/(s.TB-s.TA),1.); c=x**3*(10-15*x+6*x*x); dc=30*x*x*(1-x)**2/(s.TB-s.TA); m=(o[0].shape[-1]-1)//2; q=s.ms-m; P=[np.pad(z,((0,0),(q,q),(q,q))) for z in o[:2]]; S,St=s.ser(t); o[0]=P[0]+c*(S-P[0]); o[1]=P[1]+c*(St-P[1])+dc*(S-P[0])
        return tuple(o)
class Grid:
    def __init__(s,L,Mc): s.L=L; s.M=Mc; q=np.arange(-Mc,Mc+1); s.Ei=np.exp(-2j*np.pi*np.outer(q,np.arange(L))/L)/L; s.r={}
    def E(s,m): return s.r.setdefault(m,np.exp(2j*np.pi*np.outer(np.arange(s.L),np.arange(-m,m+1))/s.L))
    def val(s,c,al=None): m=(c.shape[-1]-1)//2; r=np.arange(-m,m+1); c=c if al is None else c*1j*(r[:,None] if al==0 else r[None,:]); return (s.E(m)@c@s.E(m).T).real
    def coef(s,v): return s.Ei@v@s.Ei.T
NZa=np.argwhere(abs(PSI)>1e-12); 
def S3(B,C): W=np.einsum('jxy,kxy->jkxy',B,C); v=np.zeros((7,7)+B.shape[1:]);
def con2(B,C):                                             # S_{li} = psi_{ijkl} B_j C_k
    v=np.zeros((7,7)+B.shape[1:])
    for i,j,k,l,g in NZ: v[l,i]+=g*B[j]*C[k]
    return v
mm=lambda a,b:np.einsum('ij...,jk...->ik...',a,b,optimize=True)
class Lin:
    """Galerkin matrices between the classes S' (test) and S"""
    def __init__(s,C,K,G): s.R=Cls(C,K,1); s.T=Cls(C,K,-1); s.G=G; reps=s.T.start[:-1]; s.kl=s.T.k[reps]; s.w=np.array([len(o[1]) for o in s.T.orb],float); s.VL=np.conj(s.T.V[reps]); kr=s.R.k; s.kr=kr; dm=s.kl[:,None,0]-kr[None,:,0]; dn=s.kl[:,None,1]-kr[None,:,1]; s.ok=(abs(dm)<=G.M)&(abs(dn)<=G.M); s.a,s.b=np.where(s.ok,dm+G.M,0),np.where(s.ok,dn+G.M,0)
    def mat(s,M0,Ma=None,Mb=None):
        g=lambda f:s.G.coef(f)[:,:,s.a,s.b]*s.ok; Q=g(M0)
        if Ma is not None: Q=Q+1j*s.kr[None,None,None,:,0]*g(Ma)+1j*s.kr[None,None,None,:,1]*g(Mb)
        t=np.einsum('ijkl,ljv->ikv',Q,s.R.V,optimize=True); return np.einsum('kiu,ikv,k->uv',s.VL,t,s.w,optimize=True).real
    def rhs(s,r): c=s.G.coef(r); a,b=s.kl[:,0]+s.G.M,s.kl[:,1]+s.G.M; return np.einsum('kiu,ik,k->u',s.VL,c[:,a,b],s.w).real
    def field(s,x): m1=int(np.ceil(1.1548*s.R.K)); d=np.zeros((4,2*m1+1,2*m1+1),complex); np.add.at(d,(slice(None),s.R.k[:,0]+m1,s.R.k[:,1]+m1),(s.R.V@x).T); return d
def fields(G,ref,t,d=None,dt=None):
    F,Fd,N,Nd=ref(t); y,yt=G.val(F),G.val(Fd); ya,yb=G.val(F,0),G.val(F,1); n,nt,na,nb=G.val(N),G.val(Nd),G.val(N,0),G.val(N,1)
    if d is not None:
        v,va,vb,vt=G.val(d),G.val(d,0),G.val(d,1),G.val(dt); ap=lambda A,x:np.einsum('ijxy,jxy->ixy',A,x); y=y+ap(n,v); yt=yt+ap(nt,v)+ap(n,vt); ya=ya+ap(na,v)+ap(n,va); yb=yb+ap(nb,v)+ap(n,vb)
    return y+yt,ya,yb,n,nt,na,nb
def operator_(f,want=True):
    Ft,Fa,Fb,n,nt,na,nb=f; Sab=con2(Fa,Fb); nT=np.swapaxes(n,0,1); r=np.einsum('lixy,ixy->lxy',Sab,Ft); R=np.einsum('jl...,l...->j...',nT,r)
    if not want: return R
    Sbt,Sta=con2(Fb,Ft),con2(Ft,Fa); A=mm(nT,Sab); B=mm(nT,Sbt); C=mm(nT,Sta); M1=mm(A,n); return R,M1,mm(B,n),mm(C,n),M1+mm(A,nt)+mm(B,na)+mm(C,nb)
if __name__=='__main__':
    K,p,t0,t1,nit=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]); ref=Ref(); C=ref.D.C; G=Grid(int(np.ceil(2*1.16*K+70)//8*8+8),int(np.ceil(2.32*K))); Ln=Lin(C,K,G); Ln.R.K=K; n=Ln.R.dim; print('K %d dim %d %d grid %d'%(K,n,Ln.T.dim,G.L),flush=True)
    ed=[t0]; D=ref.D
    while ed[-1]<ref.tc-1e-9: ed.append(ed[-1]+(ref.tc-t0)/np.ceil((ref.tc-t0)/.6-1e-9))
    ed[-1]=ref.tc
    RIGHT=np.load(SCR+os.environ['RIGHT']) if 'RIGHT' in os.environ else None      # only the cone end: t0 <= t <= t1 = the element end of RIGHT next to t1, data at t1 from RIGHT
    ed=np.array(ed+[x for x in D.ed if ref.tc+1e-9<x<=t1+1e-6])
    LEFT=np.load(SCR+os.environ['LEFT']) if 'LEFT' in os.environ else None         # only t0 <= t <= t1 with t0 an element end of LEFT and the growing components of LEFT prescribed there
    if LEFT is not None: jl=int(np.argmin(abs(LEFT['ed']-t0))); t0=LEFT['ed'][jl]; ed=np.array([t0]+[x for x in D.ed if t0+1e-6<x<=t1+1e-6]); assert abs(ed[-1]-t1)<1e-6; t1=ed[-1]
    if LEFT is not None: jl=int(np.argmin(abs(LEFT['ed']-t0))); SPL=int(os.environ.get('SPL','2')); ed=np.array(sorted(list(ed)+[a+(b-a)*i/SPL for a,b in zip(ed,ed[1:]) if a>Ref.TA-1e-9 and b<Ref.TB+1e-9 for i in range(1,SPL)]))      # shorter elements in the transition
    if RIGHT is not None: jr=int(np.argmin(abs(RIGHT['ed']-t1))); t1=RIGHT['ed'][jr]; ed=np.linspace(t0,t1,int(np.ceil((t1-t0)/.6))+1)
    ne=len(ed)-1; x,w=np.polynomial.legendre.leggauss(p); xc=(x+1)/2; xn=(1-np.cos(np.pi*np.arange(p+1)/p))/2; Vd=np.linalg.inv(np.vander(xn,increasing=True)); P=np.vander(xc,p+1,increasing=True)@Vd; dP=(np.vander(xc,p+1,increasing=True)[:,:-1]*np.arange(1,p+1))@Vd[1:]
    print('elements %d degree %d'%(ne,p),flush=True); U=np.zeros((ne*p+1,n)); se=ref.f
    if len(sys.argv)>6:                                       # start from a coarser solution (same elements and degree)
        q=np.load(SCR+sys.argv[6]); R0=Cls(C,int(q['K']),1); assert len(q['ed'])==len(ed) and abs(q['ed']-ed).max()<1e-12 and int(q['p'])==p; U[:,:R0.dim]=q['U']; assert abs(R0.V-Ln.R.V[:len(R0.k),:,:R0.dim]).max()<1e-12
    if LEFT is not None:                                      # start: LEFT itself (for t <= 4 the references agree)
        R0=Cls(C,int(LEFT['K']),1); assert int(LEFT['p'])==p and (R0.dim>n or abs(R0.V-Ln.R.V[:len(R0.k),:,:R0.dim]).max()<1e-12); m0=max(int(round((min(Ref.TA,t1)-t0)*6))*p+1,1); nc=min(R0.dim,n); U[:m0,:nc]=LEFT['U'][jl*p:jl*p+m0,:nc]; U[m0:]=U[m0-1]
    # boundary conditions
    def Aat(t): R,M1,Ma,Mb,M0=operator_(fields(G,ref,t)); return np.linalg.solve(Ln.mat(M1),Ln.mat(M0,Ma,Mb))
    def left_rows(A,sel): ev,W=np.linalg.eig(A.T); i=[k for k in range(len(ev)) if sel(ev[k].real)]; W=W[:,i]; Q,_=np.linalg.qr(np.c_[W.real,W.imag]); u,s,_=np.linalg.svd(np.c_[W.real,W.imag],full_matrices=False); return u[:,:len(i)].T,ev
    BL,evL=left_rows(Aat(t0),lambda a:a>0); BR,evR=left_rows(Aat(t1),lambda a:a<(.8 if RIGHT is None else 0.)); print('conditions left %d right %d of %d; eigenvalues -a next to the gap: left'%(len(BL),len(BR),n),np.sort(1-evL.real)[[len(BL)-1,len(BL)]],'right',np.sort(1-evR.real)[[n-len(BR)-1,n-len(BR)]],flush=True)
    if LEFT is not None:
        ev,W=np.linalg.eig(Aat(t0).T); i=np.argsort(-ev.real)[:n-len(BR)]; W=W[:,i]; u,sg,_=np.linalg.svd(np.c_[W.real,W.imag],full_matrices=False); BL=u[:,:n-len(BR)].T; print('left end: %d conditions, singular values %.1e %.1e, rates next to the gap'%(len(BL),sg[len(BL)-1],sg[len(BL)]),np.sort(ev.real)[::-1][[len(BL)-1,len(BL)]],flush=True); U0=U[0].copy()
    eps=EPS*np.exp((LAM-1)*t1); F,_,N,_=ref(t1); Js=sum(eps**j*se[j] for j in range(len(se))); ds=G.val(Js)-G.val(F); T=np.stack([sum(mu(j)*eps**j*G.val(se[j]) for j in range(len(se))),G.val(Js,0),G.val(Js,1)]+[G.val(N)[:,i] for i in range(4)],1); sol=np.linalg.solve(np.moveaxis(T,(0,1),(-2,-1)),np.moveaxis(ds,0,-1)[...,None])[...,3:,0]
    dc=G.coef(np.moveaxis(sol,-1,0)); a,b=Ln.R.k[:,0]+G.M,Ln.R.k[:,1]+G.M; dR=np.einsum('kiu,ik->u',np.conj(Ln.R.V),dc[:,a,b]).real; print('difference to the series at t1: %.2e'%np.sqrt((sol**2).sum(-1).mean()),flush=True)
    if RIGHT is not None: dR=RIGHT['U'][jr*p,:n]
    for it in range(nit+1):
        t_=time.time(); AL,AR,cc,sv=[],[],[],[]; rmax=np.zeros(ne)
        for k in range(ne):
            h=ed[k+1]-ed[k]; X=U[k*p:k*p+p+1]; Cm=np.zeros((p*n,(p+1)*n)); rr=np.zeros(p*n)
            for q in range(p):
                t=ed[k]+h*xc[q]; f=fields(G,ref,t,Ln.field(P[q]@X),Ln.field(dP[q]@X/h))
                if it==nit: rmax[k]=max(rmax[k],abs(operator_(f,False)).max()); continue
                R,M1,Ma,Mb,M0=operator_(f); B1,B0=Ln.mat(M1),Ln.mat(M0,Ma,Mb); r=Ln.rhs(R); rmax[k]=max(rmax[k],abs(R).max()); lu=sl.lu_factor(B1); B0=sl.lu_solve(lu,B0); r=sl.lu_solve(lu,r); rr[q*n:q*n+n]=-r
                Cm[q*n:q*n+n]=np.kron(P[q],B0)+np.kron(dP[q]/h,np.eye(n))
            if it==nit: continue
            Q,Rr=sl.qr(Cm[:,n:p*n]); Y=Q.T@Cm; z=Q.T@rr; m=(p-1)*n; AL.append(Y[m:,:n]); AR.append(Y[m:,p*n:]); cc.append(z[m:]); sv.append((Rr[:m],Y[:m,:n],Y[:m,p*n:],z[:m]))
        print('Newton %d: pointwise residual max %.2e (by element, last ten: %s)  %.0fs'%(it,rmax.max(),' '.join('%.0e'%x for x in rmax[-10:]),time.time()-t_),flush=True)
        if it==nit: break
        # block bidiagonal system with boundary rows: banded solve
        nL=len(BL); Nn=(ne+1)*n; kl=ku=2*n; ab=np.zeros((2*kl+ku+1,Nn)); rhs=np.zeros(Nn)
        def put(i0,j0,B): I,J=np.meshgrid(np.arange(B.shape[0])+i0,np.arange(B.shape[1])+j0,indexing='ij'); ab[kl+ku+I-J,J]=B
        put(0,0,BL); rhs[:nL]=-BL@(U[0] if LEFT is None else U[0]-U0)
        for k in range(ne): put(nL+k*n,k*n,AL[k]); put(nL+k*n,k*n+n,AR[k]); rhs[nL+k*n:nL+k*n+n]=cc[k]
        put(nL+ne*n,ne*n,BR); rhs[nL+ne*n:]=BR@(dR-U[-1]); _,_,sol_,info=sl.lapack.dgbsv(kl,ku,ab,rhs); assert info==0; Z=sol_.reshape(ne+1,n)
        dU=np.zeros_like(U)
        for k in range(ne): Rr,YL,YR,z=sv[k]; dU[k*p]=Z[k]; dU[k*p+1:k*p+p]=sl.solve_triangular(Rr,z-YL@Z[k]-YR@Z[k+1]).reshape(p-1,n)
        dU[-1]=Z[-1]; U+=dU; print('   correction max %.2e, last element %.2e ; coefficients of d by |k|: %s'%(abs(dU).max(),abs(dU[-p:]).max(),' '.join('%.0e'%abs(U[:,(Ln.R.N>=q*q)]).max() for q in (0,6,12,18,24) if q<K)),flush=True)
    np.savez(SCR+(os.environ.get('OUT','high_right.npz') if LEFT is not None else 'high_K%d.npz'%K if RIGHT is None else 'high_left.npz'),U=U,ed=ed,p=p,K=K,xn=xn,EPS=EPS,dR=dR)
