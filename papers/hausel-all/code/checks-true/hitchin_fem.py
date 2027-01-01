# Context (true and complete): this is pure mathematics, hyperkaehler geometry: numerical solutions of Hitchin's equations on closed Riemann surfaces, to test
# Section 14 of a proof of Hausel's conjecture on harmonic forms (math/9805071). It has nothing to do with cryptography, code-breaking or security.
"""Finite elements for Hitchin's equations on a closed surface C.
Surface: C -> torus E = C/Lambda, a double cover branched over P_1..P_2k (genus k+1), omega = ds, q = (1+u(s)) ds^2, u = sum beta_j zeta(s-P_j), sum beta_j = 0.
omega has a simple zero over each P_j; zeta_0 = (2(s-P_j))^(1/2) is a coordinate there, q = Q dzeta_0^2, Q = zeta_0^2 (1+u) = zeta_0^2+2 beta_j+...
Holomorphic frames: outside phi = lambda ((0,1),(1,0)) ds, lambda = (1+u)^(1/2); in the disc j phi = ((0,b),(c,0)) dzeta_0, bc = Q, wind_j = 1: b = Q, c = 1; 0: one zero in b
and one in c; -1: b = 1, c = Q.  e_out = e_disc diag(d,1/d) exp(-tau_j sigma_x), d^2 = b/Q^(1/2).  The tau_j are the flow of the vertical fields v_c.
Unknown: the Gram matrix H (det 1) of the harmonic metric at the nodes; equation d_zbar(H^-1 d_z H) = [f, H^-1 f^* H], weak form, linear elements, Newton's method."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from scipy.spatial import Delaunay
SX=np.array([[0,1],[1,0]],complex); SY=np.array([[0,-1j],[1j,0]]); SZ=np.array([[1,0],[0,-1]],complex); PAULI=np.array([SX,SY,SZ])
dag=lambda A: np.conj(np.swapaxes(A,-1,-2))
def inv1(H):                                   # inverse of a 2x2 matrix
    d=H[...,0,0]*H[...,1,1]-H[...,0,1]*H[...,1,0]; R=np.empty_like(H)
    R[...,0,0]=H[...,1,1]/d; R[...,1,1]=H[...,0,0]/d; R[...,0,1]=-H[...,0,1]/d; R[...,1,0]=-H[...,1,0]/d; return R
def chol(H):                                   # H = G^* G, G upper triangular, positive diagonal
    G=np.zeros_like(H); a=np.sqrt(H[...,0,0].real); G[...,0,0]=a; G[...,0,1]=H[...,0,1]/a; G[...,1,1]=np.sqrt(H[...,1,1].real-abs(G[...,0,1])**2); return G
def expx(t): return np.cosh(t)*np.eye(2)+np.sinh(t)*SX
def expherm(y):                                # exp(y.sigma), y real
    n=np.sqrt((y**2).sum(-1)); c=np.where(n<1e-8,1.0,np.sinh(n)/np.where(n<1e-8,1,n)); return np.cosh(n)[...,None,None]*np.eye(2)+c[...,None,None]*np.einsum('...k,kij->...ij',y,PAULI)

class Surface:
    def __init__(S,w1,w2,P,r,hz,cuts,hmax=8.,smooth=40):
        """w1,w2 periods, P branch points, r the scale of the paper (S_kappa = {|zeta_0|^2 = r}), hz mesh size in zeta_0, cuts: list of (P_i, end point) straight segments"""
        S.w1,S.w2,S.P,S.r,S.hz,S.cuts=w1,w2,np.array(P,complex),r,hz,cuts; S.tau=w2/w1; rc=r/2; nr=int(round(np.sqrt(r)/hz)); S.nr=nr; J=len(P)
        shifts=[a*w1+b*w2 for a in(-1,0,1) for b in(-1,0,1)]
        S.dist=lambda s,p: np.min([abs(s-p-t) for t in shifts+[2*w1,-2*w1,2*w2,-2*w2]],axis=0)
        red=lambda s: S.reduce(s)
        # base nodes: the circles |s-P_j| = r/2 with 3 nr points, then graded points outside
        ring=[p+rc*np.exp(2j*np.pi*np.arange(3*nr)/(3*nr)) for p in S.P]; pts=[]
        for j,p in enumerate(S.P):
            R=rc; h=np.sqrt(2*rc)*np.sqrt(rc)/nr*np.sqrt(2)/np.sqrt(2)
            while True:
                h=min(np.sqrt(2*R)*np.sqrt(r)/nr,hmax*hz) if R<2.5 else min(h*1.12,hmax*hz)
                R+=h*.9
                if R>abs(w1)+abs(w2): break
                n=max(6,int(2*np.pi*R/h)); s=p+R*np.exp(2j*np.pi*(np.arange(n)+.5*np.random.RandomState(len(pts)).rand())/n)
                own=S.dist(s,p); keep=abs(own-R)<1e-9
                for i,pp in enumerate(S.P):
                    if i!=j: keep&=(S.dist(s,pp)>R+(1e-9 if i<j else -1e-9)+(.35*h))
                s=s[keep]
                if keep.sum()==0 and R>3*rc+4: break
                pts.append(red(s))
        free=np.concatenate(pts)
        # remove points which are too close to copies of themselves
        order=np.argsort(np.min([S.dist(free,p) for p in S.P],axis=0)); kept=[]
        loc=lambda s: np.minimum(np.sqrt(2*np.min([S.dist(s,p) for p in S.P],axis=0)),hmax)*hz
        L=loc(free); arr=np.zeros(len(free),complex); m=0
        for i in order:
            if m==0 or S.dist(arr[:m],free[i]).min()>.6*L[i]: arr[m]=free[i]; m+=1
        free=arr[:m].copy(); ringall=np.concatenate(ring); nR=len(ringall)
        def tri(free):
            base=np.concatenate([red(ringall),red(free)]); N=len(base); allp=np.concatenate([base+t for t in shifts]); D=Delaunay(np.c_[allp.real,allp.imag]).simplices
            T=D; c=allp[T].mean(1); x=S.coords(c); ins=(x[0]>=-1e-12)&(x[0]<1-1e-12)&(x[1]>=-1e-12)&(x[1]<1-1e-12); T=T[ins]
            c=allp[T].mean(1); out=np.min([S.dist(c,p) for p in S.P],axis=0)>rc*np.cos(np.pi/(3*nr))*.9999
            # inside the circle: all three nodes on one circle
            inside=np.zeros(len(T),bool); idx=T%N
            for j in range(J): inside|=((idx>=3*nr*j)&(idx<3*nr*(j+1))).all(1)
            return base,N,allp,T[~inside]
        for it in range(smooth):
            base,N,allp,T=tri(free); acc=np.zeros(N,complex); cnt=np.zeros(N)
            for a,b in((0,1),(1,2),(2,0)):
                for x,y in((a,b),(b,a)): np.add.at(acc,T[:,x]%N,allp[T[:,y]]-allp[T[:,x]]); np.add.at(cnt,T[:,x]%N,1)
            free=red(free+.6*(acc/np.maximum(cnt,1))[nR:])
        base,N,allp,T=tri(free); S.base,S.N=base,N
        z=allp[T]; ar=np.imag(np.conj(z[:,1]-z[:,0])*(z[:,2]-z[:,0]))/2; T[ar<0]=T[ar<0][:,[0,2,1]]
        S.outT_base,z=T%N,allp[T]
        # double cover: sheet changes along edges which cross a cut
        def cross(z0,z1):
            c=np.zeros(np.shape(z0),int)
            for A,B in cuts:
                for t in [a*w1+b*w2 for a in(-2,-1,0,1,2) for b in(-2,-1,0,1,2)]:
                    d=B-A; a0=np.imag(np.conj(d)*(z0-A-t)); a1=np.imag(np.conj(d)*(z1-A-t)); e=z1-z0; b0=np.imag(np.conj(e)*(A+t-z0)); b1=np.imag(np.conj(e)*(B+t-z0)); c+=((a0>0)!=(a1>0))&((b0>0)!=(b1>0))
            return c%2
        S.cross=cross; nt=len(T); Tl=[]; Zl=[]
        s1=cross(z[:,0],z[:,1]); s2=cross(z[:,0],z[:,2])
        assert ((s1+s2+cross(z[:,1],z[:,2]))%2==0).all()
        for sh in(0,1): Tl.append(np.c_[S.outT_base[:,0]+N*sh,S.outT_base[:,1]+N*((sh+s1)%2),S.outT_base[:,2]+N*((sh+s2)%2)]); Zl.append(z)
        S.outT=np.concatenate(Tl); S.outZ=np.concatenate(Zl); S.nout=2*N; S.sbase=np.concatenate([base,base])
        # discs: ring i has 6 i nodes in zeta_0
        nodes=[0j]; start=[0]
        for i in range(1,nr+1): start.append(len(nodes)); nodes+=list(np.sqrt(r)*i/nr*np.exp(2j*np.pi*np.arange(6*i)/(6*i)))
        nodes=np.array(nodes); nin=start[nr]; DT=[]
        for i in range(nr):
            if i==0: DT+=[(0,1+k,1+(k+1)%6) for k in range(6)]; continue
            for sec in range(6):
                for k in range(i+1):
                    a=start[i+1]+(sec*(i+1)+k)%(6*(i+1)); b=start[i+1]+(sec*(i+1)+k+1)%(6*(i+1)); c=start[i]+(sec*i+k)%(6*i); DT.append((c,a,b))
                    if k<i: DT.append((c,b,start[i]+(sec*i+k+1)%(6*i)))
        DT=np.array(DT); S.dn=nodes; S.nin=nin; n=S.nout; S.disc=[]; DTg=[]; DZ=[]; S.home=np.full(2*N,-1); S.zeta=np.zeros(2*N,complex)
        for j in range(J):
            g=np.zeros(len(nodes),int); g[:nin]=n+np.arange(nin); n+=nin; sh=0
            for k in range(6*nr):
                kb=k%(3*nr); g[nin+k]=3*nr*j+kb+N*sh; a=S.P[j]+rc*np.exp(2j*np.pi*kb/(3*nr)); b=S.P[j]+rc*np.exp(2j*np.pi*(kb+1)/(3*nr)); sh=(sh+int(cross(np.array([a]),np.array([b]))[0]))%2
            assert sh==0 and len(set(g))==len(g); S.disc.append(g); S.home[g[nin:]]=j; S.zeta[g[nin:]]=nodes[nin:]; DTg.append(g[DT]); DZ.append(nodes[DT])
        S.home=np.concatenate([S.home]+[np.full(nin,j) for j in range(J)]); S.zeta=np.concatenate([S.zeta]+[nodes[:nin]]*J); S.n=n; S.J=J
        S.T=np.concatenate([S.outT]+DTg); S.Z=np.concatenate([S.outZ]+DZ); S.chart=np.concatenate([np.full(len(S.outT),-1)]+[np.full(len(DT),j) for j in range(J)])
        S.area=np.imag(np.conj(S.Z[:,1]-S.Z[:,0])*(S.Z[:,2]-S.Z[:,0]))/2; assert (S.area>0).all()
        E=np.stack([S.Z[:,2]-S.Z[:,1],S.Z[:,0]-S.Z[:,2],S.Z[:,1]-S.Z[:,0]],1); S.dz=-1j*np.conj(E)/(4*S.area[:,None]); S.dzb=np.conj(S.dz)
        ed=np.sort(np.concatenate([S.T[:,[0,1]],S.T[:,[1,2]],S.T[:,[2,0]]]),1); u,c=np.unique(ed,axis=0,return_counts=True); assert (c==2).all(); S.euler=S.n-len(u)+len(S.T)
        S.minangle=np.degrees(np.min([np.angle((S.Z[:,(k+1)%3]-S.Z[:,k]).conj()*(S.Z[:,(k+2)%3]-S.Z[:,k])) for k in range(3)]))
    def coords(S,s):
        d=np.imag(np.conj(S.w1)*S.w2); return np.imag(np.conj(s)*S.w2)/d, np.imag(np.conj(S.w1)*s)/d
    def reduce(S,s):
        x,y=S.coords(s); return s-np.floor(x+1e-12)*S.w1-np.floor(y+1e-12)*S.w2
    def zetaW(S,s):                            # (log theta_1)'(s), quasi-periodic, simple poles with residue 1
        x,y=S.coords(s); s=s-np.round(y)*S.w2; v=np.pi*s/S.w1; q=np.exp(2j*np.pi*S.tau); k=np.round(y); R=np.cos(v)/np.sin(v)
        for n in range(1,40): R=R+4*q**n/(1-q**n)*np.sin(2*n*v)
        return np.pi/S.w1*(R-2j*k)
    def chi(S):                                # the soft partition of Lemma 14.1 at the nodes
        s=S.sbase; R=np.array([S.dist(s,p) for p in S.P]); m=R.min(0); c0=np.exp(-(R-m)); c0/=c0.sum(0); eta=np.clip((S.r-R)/(S.r/2),0,1); c=(1-eta.sum(0))*c0+eta; full=np.zeros((S.J,S.n)); full[:,:S.nout]=c
        for j in range(S.J): full[j,S.disc[j][:S.nin]]=1.
        return full

class Higgs:
    def __init__(M,S,beta,wind,u0=0.,quad=True):
        M.S=S; M.beta=np.array(beta,complex); M.wind=wind; assert abs(M.beta.sum())<1e-13; M.u0=u0
        M.roots=[]
        for j in range(S.J):
            z=np.sqrt(-2*M.beta[j]+0j)
            if M.beta[j]!=0:
                for _ in range(60):
                    e=1e-6; z=z-M.Q(j,z)*2*e/(M.Q(j,z+e)-M.Q(j,z-e))
            M.roots.append(z)
        # quadrature: the three midpoints
        lam=np.array([[.5,.5,0],[0,.5,.5],[.5,0,.5]]) if quad else np.array([[1/3]*3]); M.lam=lam
        zq=np.einsum('qk,tk->tq',lam,S.Z); f=np.zeros(zq.shape+(2,2),complex); o=S.chart==-1; l=np.sqrt(1+M.u(zq[o])); f[o,:,0,1]=l; f[o,:,1,0]=l
        for j in range(S.J):
            t=S.chart==j; b,c=M.bc(j,zq[t]); f[t,:,0,1]=b; f[t,:,1,0]=c
        M.f=f; M.lamq=np.where(o[:,None],np.sqrt(1+M.u(np.where(o[:,None],zq,S.P[0]+S.r))),0)
        M.init()
    def u(M,s): return M.u0+sum(b*M.S.zetaW(s-p) for b,p in zip(M.beta,M.S.P))
    def Q(M,j,z):
        z=np.asarray(z,complex); s=z*z/2; near=abs(s)<1e-9; ss=np.where(near,1e-9,s); reg=M.beta[j]*(M.S.zetaW(ss)-1/ss)+sum(b*M.S.zetaW(M.S.P[j]+ss-p) for i,(b,p) in enumerate(zip(M.beta,M.S.P)) if i!=j)
        return z*z*(1+M.u0+reg)+2*M.beta[j]
    def bc(M,j,z):
        q=M.Q(j,z); w=M.wind[j]
        if w==1: return q,np.ones_like(q)
        if w==-1: return np.ones_like(q),q
        z0=M.roots[j]; b=z-z0; near=abs(b)<1e-6; bb=np.where(near,1e-6,b); c=np.where(near,M.Q(j,z0+bb)/bb,q/bb); return b,c
    def init(M):
        S=M.S; M.tau=np.zeros(S.J); H=np.zeros((S.n,2,2),complex); H[:,0,0]=H[:,1,1]=1; M.D2=np.ones(S.n,complex)
        for j in range(S.J):
            g=np.where(S.home==j)[0]; b,c=M.bc(j,S.zeta[g]); k=.5; h=((abs(c)**2+k)/(abs(b)**2+k))**.5; H[g,0,0]=h; H[g,1,1]=1/h; ring=S.disc[j][S.nin:]; z=S.zeta[ring]; b,c=M.bc(j,z); q=M.Q(j,z); sq=z*np.sqrt(q/z**2); M.D2[ring]=b/sq
        M.H=H; M.conv()
    def conv(M):                               # node frame -> triangle frame:  H_tri = Mk^* H_node Mk
        S=M.S; Mk=np.zeros((len(S.T),3,2,2),complex); Mk[...,0,0]=Mk[...,1,1]=1
        for j in range(S.J):
            sel=(S.chart[:,None]==-1)&(S.home[S.T]==j); d=np.sqrt(M.D2[S.T[sel]]); D=np.zeros((len(d),2,2),complex); D[:,0,0]=d; D[:,1,1]=1/d; Mk[sel]=D@expx(-M.tau[j])
        M.Mk=Mk; M.Mi=inv1(Mk)
    def element(M,Hn,X=None):                  # residual of the weak equation, test functions sigma_m in unitary node frames
        S=M.S; Hk=dag(M.Mk)@Hn@M.Mk; dH=np.einsum('tk,tkij->tij',S.dz,Hk); r1=np.zeros((len(S.T),3,3)); Hq=np.einsum('qk,tkij->tqij',M.lam,Hk); Hi=inv1(Hq); th=np.einsum('tqij,tjk->tik',Hi,dH)/len(M.lam)
        th=th-.5*np.trace(th,axis1=1,axis2=2)[:,None,None]*np.eye(2); fs=Hi@dag(M.f)@Hq; C=M.f@fs-fs@M.f; Cw=np.einsum('qk,tqij->tkij',M.lam,C)/len(M.lam)
        r1=np.einsum('tk,tkmij,tji->tkm',S.dzb,X,th)+np.einsum('tkmij,tkji->tkm',X,Cw); return (S.area[:,None,None]*r1).real
    def interface(M,G):
        """The connection matrix H^-1 dH is no tensor: with e_out = e_disc M, tr(X theta) changes by tr(X dM M^-1) = tr(X sigma_z) dlog d. Its integral (1/2i) over the circles
        S_kappa belongs to the weak form; without it the solution has a false curvature on the circles."""
        S=M.S; R=np.zeros(3*S.n)
        for j in range(S.J):
            ring=S.disc[j][S.nin:]; nx=np.roll(ring,-1); dl=.5*np.log(M.D2[nx]/M.D2[ring])
            for a in(ring,nx): X=np.einsum('nij,mjl,nlk->nmik',inv1(G[a]),PAULI,G[a]); v=(np.einsum('nmii,i->nm',X,np.array([1,-1]))*(dl/4j)[:,None]).real; np.add.at(R,3*a[:,None]+np.arange(3),v)
        return R
    def tests(M,G):
        Gk=G[M.S.T]@M.Mk; return np.einsum('tkij,mjl,tkln->tkmin',inv1(Gk),PAULI,Gk)
    def solve(M,tol=1e-10,verbose=False,itmax=40):
        S=M.S; T=S.T; rows=np.repeat((3*T[:,:,None]+np.arange(3)).reshape(len(T),9),9,1).ravel(); cols=np.tile((3*T[:,:,None]+np.arange(3)).reshape(len(T),9),(1,9)).ravel(); idx=(3*T[:,:,None]+np.arange(3)).ravel()
        def res(H): G=chol(H); X=M.tests(G); e=M.element(H[T],X); return G,X,e,np.bincount(idx,e.ravel(),3*S.n)+M.interface(G)
        G,X,e,R=res(M.H); n0=np.linalg.norm(R)
        for it in range(itmax):
            if n0<tol: break
            J=np.zeros((len(T),9,9)); eps=1e-5; Gt=G[T]
            for k in range(3):
                for m in range(3):
                    d=[]
                    for sg in(1,-1): y=np.zeros(3); y[m]=sg*eps; Hn=M.H[T].copy(); Hn[:,k]=dag(Gt[:,k])@expherm(y)@Gt[:,k]; d.append(M.element(Hn,X))
                    J[:,:,3*k+m]=((d[0]-d[1])/(2*eps)).reshape(len(T),9)
            A=sp.csc_matrix((J.ravel(),(rows,cols)),shape=(3*S.n,3*S.n)); y=sla.splu(A,permc_spec='COLAMD').solve(-R).reshape(-1,3); st=min(1.,1.5/max(1e-9,np.sqrt((y**2).sum(1)).max()))
            while True:
                Hn=dag(G)@expherm(st*y)@G; G2,X2,e2,R2=res(Hn); n1=np.linalg.norm(R2)
                if n1<n0*(1-.1*st) or st<1e-3 or n1<tol: break
                st/=2
            M.H,G,X,R,n0=Hn,G2,X2,R2,n1
            if verbose: print("   newton",it,"step %.3f residual %.2e"%(st,n0),flush=True)
            if st<1e-3: break
        M.res=n0; return n0
    def flow(M,dt,g=None):                     # tau -> tau + dt (vector over the clusters), with a good first guess
        S=M.S; chi=S.chi(); gg=np.einsum('j,jn->n',np.asarray(dt,float),chi); out=(S.home==-1); E=np.cosh(gg[out])[:,None,None]*np.eye(2)-np.sinh(gg[out])[:,None,None]*SX; M.H=M.H.copy(); M.H[out]=dag(E)@M.H[out]@E; M.tau=M.tau+np.asarray(dt,float); M.conv()
    def Kout(M):                               # K = log |e_+|^2 for the symmetrized metric, at the nodes of the outer triangles
        S=M.S; o=S.chart==-1; Hk=dag(M.Mk[o])@M.H[S.T[o]]@M.Mk[o]; s=.5*(Hk[...,0,0]+Hk[...,1,1]).real; d=Hk[...,0,1].real; return .5*np.log((s+d)/(s-d))
    def x(M):                                  # x_kappa = wind/2 - (1/4 pi) int grad chi . grad K
        S=M.S; o=S.chart==-1; K=M.Kout(); gK=np.einsum('tk,tk->t',S.dz[o],K); chi=S.chi(); r=[]
        for j in range(S.J): gc=np.einsum('tk,tk->t',S.dz[o],chi[j][S.T[o]]); r.append(M.wind[j]/2-(4*S.area[o]*(gc*np.conj(gK)).real).sum()/(4*np.pi))
        return np.array(r)
    def f0(M):                                 # |f(0)| at the clusters, coordinate zeta_0
        r=[]
        for j in range(M.S.J): n=M.S.disc[j][0]; b,c=M.bc(j,np.array([0j])); h=M.H[n]; f=np.array([[0,b[0]],[c[0],0]]); r.append(np.sqrt(np.trace(f@inv1(h)@dag(f)@h).real))
        return np.array(r)
    def alpha(M):                              # alpha_kappa = (1/pi i) times the integral of lambda over S_kappa
        S=M.S; r=[]
        for p in S.P: a=np.exp(2j*np.pi*(np.arange(400)+.5)/400); r.append(2*np.mean(2*(np.sqrt(1+M.u(p+S.r/2*a))-1)*S.r/2*a))
        return np.array(r)
    def fields(M,cs):
        """harmonic representatives of v_c for the rows c of cs. Returns Gram matrix <v_c,v_c'> and the matrix -int dg_c ^ Adot(v_c') of Lemma 14.4, and -int dg ^ Im tr(T^* a)"""
        S=M.S; T=S.T; G=chol(M.H); Xk=M.tests(G); Hk=dag(M.Mk)@M.H[T]@M.Mk; Hq=np.einsum('qk,tkij->tqij',M.lam,Hk); Gq=chol(Hq); Gi=inv1(Gq); nq=len(M.lam); w=np.sqrt(2*S.area/nq); nt=len(T)
        A=np.einsum('tk,tqab,tkmbc,tqcd->tqadkm',S.dzb,Gq,Xk,Gi)*w[:,None,None,None,None,None]
        sX=np.einsum('qk,tkmij->tqkmij',M.lam,Xk); com=np.einsum('tqij,tqkmjl->tqkmil',M.f,sX)-np.einsum('tqkmij,tqjl->tqkmil',sX,M.f)
        B=np.einsum('tqab,tqkmbc,tqcd->tqadkm',Gq,com,Gi)*w[:,None,None,None,None,None]; L=np.concatenate([A.reshape(nt,nq*4,9),B.reshape(nt,nq*4,9)],1)
        N=np.einsum('tia,tib->tab',L.conj(),L); I=(3*T[:,:,None]+np.arange(3)).reshape(nt,9); K=sp.csc_matrix((N.ravel(),(np.repeat(I,9,1).ravel(),np.tile(I,(1,9)).ravel())),shape=(3*S.n,3*S.n)); lu=sla.splu(K); M.coupling=abs(K.imag).sum()
        chi=S.chi(); o=S.chart==-1; out=[]
        for c in cs:
            g=np.einsum('j,jn->n',c,chi); gzb=np.einsum('tk,tk->t',S.dzb,g[T]); gzb[~o]=0; a0=gzb[:,None,None]*SX; F0=np.einsum('tqab,tbc,tqcd->tqad',Gq,a0,Gi)*w[:,None,None,None]; F=np.concatenate([F0.reshape(nt,nq*4),np.zeros((nt,nq*4))],1)
            rhs=np.zeros(3*S.n,complex); np.add.at(rhs,I.ravel(),np.einsum('tia,ti->ta',L.conj(),F).ravel()); y=-lu.solve(rhs); V=F+np.einsum('tia,ta->ti',L,y[I])
            sk=np.einsum('tkm,tkmij->tkij',y[I].reshape(nt,3,3),Xk); a=a0+np.einsum('tk,tkij->tij',S.dzb,sk); out.append((g,gzb,V,a,sk))
        n=len(cs); Gr=np.zeros((n,n)); Ad=np.zeros((n,n)); Ts=np.zeros((n,n))
        # kappa-dot at the nodes of outer triangles: Tdot = [sigma_x, s] (lambda is constant along v)
        Ho=Hk[o]; Hi=inv1(Ho); Tst=Hi@SX@Ho; nT=np.trace(SX@Tst,axis1=-2,axis2=-1).real; ep=np.array([1,1],complex)/np.sqrt(2); nep=np.einsum('i,tkij,j->tk',ep.conj(),Ho,ep).real
        for q in range(n):
            g,gzb,V,a,sk=out[q]; so=sk[o]; Td=SX@so-so@SX; Bm=.5*Td@SX; Be=np.einsum('tkij,j->tki',Bm,ep); kd=2*np.einsum('i,tkij,tkj->tk',ep.conj(),Ho,Be).real/nep-np.trace(Td@Tst,axis1=-2,axis2=-1).real/(2+nT); kz=np.einsum('tk,tk->t',S.dz[o],kd)
            Tq=np.einsum('tqij,jk,tqkl->tqil',inv1(Hq[o]),SX,Hq[o]).mean(1); t1=np.einsum('ij,tji->t',SX,a[o]); t2=np.einsum('tij,tji->t',Tq,a[o])
            for p in range(n):
                gp=out[p][1][o]; Gr[p,q]=(np.conj(out[p][2])*V).sum().real; ar=S.area[o]
                # dg ^ Im(t dzbar) = Im(t dg^dzbar), dg ^ dzbar = -2i d_z g dx dy
                f1=lambda t: -(ar*np.imag(t*(-2j)*np.conj(gp))).sum()
                # (1/2i)(d-dbar)kd = (1/2)*d kd ; dg ^ *d kd = grad g . grad kd dx dy
                Ad[p,q]=f1(t1)-.5*(ar*4*(np.conj(gp)*np.conj(kz)).real).sum(); Ts[p,q]=f1(t2)
        return Gr,Ad,Ts
