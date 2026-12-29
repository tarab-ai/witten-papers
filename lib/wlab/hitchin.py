# Context (true and complete): numerical solutions of Hitchin's equations on closed Riemann surfaces (hyperkaehler geometry, pure mathematics). Nothing to do with cryptography or security.
"""Rank 2 solutions of Hitchin's equations F + [phi,phi^*] = 0 on the surfaces of surface.py, their tangent vectors and the functions x_kappa of the paper hausel-all, Section 14.

q = -det phi = (1+u) ds^2, u = u0 + sum_j beta_j zetaW(s-P_j), sum beta_j = 0: near each double zero P_j of omega^2 = ds^2 two zeros of q at distance O(|beta_j|^(1/2)) in zeta.
Holomorphic frames: outside phi = lambda ((0,1),(1,0)) ds, lambda = (1+u)^(1/2); on the disc j phi = ((0,b),(c,0)) dzeta, bc = Q, q = Q dzeta^2; wind[j] = 1: b = Q, c = 1;
0: one zero in b, one in c; -1: b = 1, c = Q. The degree of the bundle has the parity of sum wind. e_out = e_disc M, M = diag(d,1/d) exp(-tau_j sigma_x), d^2 = b/Q^(1/2).
tau: flow of the vertical fields v_c, c = tau. Every tau gives a true solution; tau = 0 is a fixed point of phi -> -phi.
Unknown: the Gram matrix H (det 1) of the harmonic metric in these frames, at the nodes. Weak form of d_zbar(H^-1 d_z H) = [f, H^-1 f^* H] for the test functions X = G^-1 sigma_m G, H = G^* G,
linear in the holomorphic frame of each triangle. The connection matrix H^-1 dH is no tensor, so the change of frames contributes (1/2i) int tr(X sigma_z) dlog d over the circles S_j.
The error of all results is O(h^2) in the mesh size h; use two or three meshes and extrapolate()."""
import numpy as np
from .sparse import ElementPattern,Factor,_kernels
SX=np.array([[0,1],[1,0]],complex); SY=np.array([[0,-1j],[1j,0]]); SZ=np.array([[1,0],[0,-1]],complex); PAULI=np.array([SX,SY,SZ]); MID=np.array([[.5,.5,0],[0,.5,.5],[.5,0,.5]])
dag=lambda A: np.conj(np.swapaxes(A,-1,-2))
def mul(A,B):
    A,B=np.broadcast_arrays(A,B); R=np.empty(A.shape,np.result_type(A,B))
    for i in(0,1):
        for j in(0,1): R[...,i,j]=A[...,i,0]*B[...,0,j]+A[...,i,1]*B[...,1,j]
    return R
def inv(H): d=H[...,0,0]*H[...,1,1]-H[...,0,1]*H[...,1,0]; R=np.empty_like(H); R[...,0,0]=H[...,1,1]/d; R[...,1,1]=H[...,0,0]/d; R[...,0,1]=-H[...,0,1]/d; R[...,1,0]=-H[...,1,0]/d; return R
def chol(H): G=np.zeros_like(H); a=np.sqrt(H[...,0,0].real); G[...,0,0]=a; G[...,0,1]=H[...,0,1]/a; G[...,1,1]=np.sqrt(H[...,1,1].real-abs(G[...,0,1])**2); return G
def expx(t): t=np.asarray(t); return np.cosh(t)[...,None,None]*np.eye(2)+np.sinh(t)[...,None,None]*SX
def expherm(y): n=np.sqrt((y**2).sum(-1)); c=np.where(n<1e-8,1.,np.sinh(n)/np.where(n<1e-8,1,n)); return np.cosh(n)[...,None,None]*np.eye(2)+c[...,None,None]*np.tensordot(y,PAULI,1)
def extrapolate(values,h):
    """value at mesh size 0 from the two finest meshes, error O(h^2); h: the mesh sizes, decreasing"""
    a,b=h[-2]**2,h[-1]**2; return values[-1]+(values[-1]-values[-2])*b/(a-b)
class NoConvergence(ArithmeticError): pass
class Higgs:
    def __init__(M,S,beta,wind,u0=0.,tau=None,roots=None,kernels=True):
        """roots[j] (only for wind[j] = 0): which of the two zeros of q in the disc j is the zero of b; None: chosen by the program, see M.roots"""
        M.S=S; M.beta=np.array(beta,complex); M.wind=list(wind); M.u0=u0; M.K=_kernels() if kernels else None
        if abs(M.beta.sum())>1e-13*(1+abs(M.beta).max()): raise ValueError("the sum of beta has to be 0")
        M.roots=[M._root(j) for j in range(S.J)] if roots is None else list(roots)
        z=np.einsum('qk,tk->tq',MID,S.Z); f=np.zeros(z.shape+(2,2),complex); o=S.chart==-1; l=np.sqrt(1+M.u(z[o])); f[o,:,0,1]=l; f[o,:,1,0]=l
        for j in range(S.J): t=S.chart==j; b,c=M.bc(j,z[t]); f[t,:,0,1]=b; f[t,:,1,0]=c
        M.f=f; M.pattern=ElementPattern(S.T,S.n); M._T=np.ascontiguousarray(S.T,dtype=np.int64); M.chi=S.partition(); M.F=None; M.tau=np.zeros(S.J); M.log=[]; M._start()
        if tau is not None: M.solve(); M.go(tau)
    # the quadratic differential
    def u(M,s): return M.u0+sum(b*M.S.zetaW(s-p) for b,p in zip(M.beta,M.S.P))
    def Q(M,j,z):
        z=np.asarray(z,complex); s=z*z/2; s=np.where(abs(s)<1e-9,1e-9,s); reg=M.beta[j]*(M.S.zetaW(s)-1/s)+sum(b*M.S.zetaW(M.S.P[j]+s-p) for i,(b,p) in enumerate(zip(M.beta,M.S.P)) if i!=j); return z*z*(1+M.u0+reg)+2*M.beta[j]
    def _root(M,j):
        z=np.sqrt(-2*M.beta[j]+0j)
        if M.beta[j]==0: return z
        for _ in range(60): e=1e-6; d=M.Q(j,z)*2*e/(M.Q(j,z+e)-M.Q(j,z-e)); z=z-d
        if abs(z)>=np.sqrt(M.S.r) or abs(d)>1e-9: raise ValueError("the zeros of q at P_%d are not inside the disc"%j)
        return complex(z)
    def bc(M,j,z):
        q=M.Q(j,z); w=M.wind[j]
        if w==1: return q,np.ones_like(q)
        if w==-1: return np.ones_like(q),q
        b=z-M.roots[j]; n=abs(b)<1e-6; e=np.where(n,1e-6,b); return b,np.where(n,M.Q(j,M.roots[j]+e)/e,q/e)
    def alpha(M):
        """alpha_kappa = (1/pi i) int lambda over S_kappa"""
        a=np.exp(2j*np.pi*(np.arange(400)+.5)/400)*M.S.r/2; return np.array([4*np.mean((np.sqrt(1+M.u(p+a))-1)*a) for p in M.S.P])
    # frames
    def _start(M):
        S=M.S; H=np.zeros((S.n,2,2),complex); H[:,0,0]=H[:,1,1]=1; M.D2=np.ones(S.n,complex)
        for j in range(S.J):
            g=np.where(S.home==j)[0]; b,c=M.bc(j,S.zeta[g]); h=((abs(c)**2+.5)/(abs(b)**2+.5))**.5; H[g,0,0]=h; H[g,1,1]=1/h; g=S.ring(j); z=S.zeta[g]; b,c=M.bc(j,z); M.D2[g]=b/(z*np.sqrt(M.Q(j,z)/z**2))
        M.H=H; M._frames()
    def _frames(M):
        S=M.S; Mk=np.zeros((len(S.T),3,2,2),complex); Mk[...,0,0]=Mk[...,1,1]=1
        for j in range(S.J): q=(S.chart[:,None]==-1)&(S.home[S.T]==j); d=np.sqrt(M.D2[S.T[q]]); D=np.zeros((len(d),2,2),complex); D[:,0,0]=d; D[:,1,1]=1/d; Mk[q]=mul(D,expx(-M.tau[j]))
        M.Mk=Mk
    def _corners(M,H,tests=True):
        """metric at the corners of the triangles and the test functions, both in the frame of the triangle"""
        if M.K is None: return np.ascontiguousarray(M.metric(H)),M.tests(chol(H)) if tests else None
        nt=len(M.S.T); Hk=np.empty((nt,3,2,2),complex); X=np.empty((nt,3,3,2,2),complex) if tests else None; M.K.hk_corners(nt,M._T.ctypes.data,M.Mk.ctypes.data,np.ascontiguousarray(H).ctypes.data,Hk.ctypes.data,X.ctypes.data if tests else None); return Hk,X
    def metric(M,H=None): return mul(mul(dag(M.Mk),(M.H if H is None else H)[M.S.T]),M.Mk)     # at the corners of the triangles, in the frame of the triangle
    def tests(M,G): Gk=mul(G[M.S.T],M.Mk); Gi=inv(Gk); return np.ascontiguousarray(np.stack([mul(mul(Gi,s),Gk) for s in PAULI],2))
    # Newton's method
    def _elements(M,Hk,X,jac):
        S=M.S; nt=len(S.T); R=np.zeros((nt,9)); J=np.zeros((nt,9,9)) if jac else None
        if M.K is not None: p=lambda a: None if a is None else a.ctypes.data; M.K.hk_newton(nt,3,p(MID),p(S.dz),p(S.area),p(Hk),p(X),p(M.f),p(R),p(J)); return R,J
        dH=np.einsum('tk,tkij->tij',S.dz,Hk)[:,None]; Hq=np.einsum('qk,tkij->tqij',MID,Hk); Hi=inv(Hq); T1=mul(Hi,dH); fs=mul(mul(Hi,dag(M.f)),Hq); com=lambda a,b: mul(a,b)-mul(b,a); C=com(M.f,fs); x=X.reshape(nt,9,2,2); db=np.repeat(S.dzb,3,1); w=np.repeat(MID,3,1)
        tr=lambda a,b: np.einsum('...ij,...ji->...',a,b); a=S.area[:,None]; R=(a*(db*tr(x,T1.mean(1)[:,None])+sum(w[q]*tr(x,C[:,q,None]) for q in range(3))/3)).real
        if jac:
            Y=mul(np.repeat(Hk,3,1),x); dz=np.repeat(S.dz,3,1)
            for q in range(3):
                W=mul(Hi[:,q,None],Y); dt=dz[:,:,None,None]*W-w[q][:,None,None]*mul(W,T1[:,q,None]); dC=com(M.f[:,q,None],com(fs[:,q,None],W))
                J+=np.einsum('t,ta,taij,tcji->tac',S.area,db,x,dt,optimize=True).real/3+np.einsum('t,a,c,taij,tcji->tac',S.area,w[q],w[q],x,dC,optimize=True).real/3
        return R,J
    def _circles(M,G):
        S=M.S; R=np.zeros(3*S.n)
        for j in range(S.J):
            g=S.ring(j); nx=np.roll(g,-1); dl=.5*np.log(M.D2[nx]/M.D2[g])
            for a in(g,nx): v=(np.einsum('nmij,ji->nm',np.stack([mul(mul(inv(G[a]),s),G[a]) for s in PAULI],1),SZ)*(dl/4j)[:,None]).real; np.add.at(R,3*a[:,None]+np.arange(3),v)
        return R
    def _residual(M,H,jac=False):
        G=chol(H); r,J=M._elements(*M._corners(H),jac); i=(3*M.S.T[:,:,None]+np.arange(3)).ravel(); return G,np.bincount(i,r.ravel(),3*M.S.n)+M._circles(G),J
    def solve(M,tol=1e-10,itmax=60,reuse=False):
        """Newton's method with step control. reuse=True: begin with the factorization of the last solution (good after a small change of tau); a new one is made when it converges slowly.
        M.res: residual reached; M.err: size of the last correction, an estimate of the error of log H before that correction"""
        G,R,_=M._residual(M.H); n0=np.linalg.norm(R); fresh=False; M.log=[n0]
        for it in range(itmax):
            if n0<tol: M.res=n0; return n0
            if not(reuse and M.F is not None) or it and not fresh and n0>.2*M.log[-2]:
                J=M.pattern.assemble(M._residual(M.H,True)[2]); fresh=True; reuse=False
                if M.F is None: M.F=Factor(J)
                else: M.F.update(J)
            else: fresh=False
            y=M.F.solve(-R).reshape(-1,3); M.err=np.sqrt((y**2).sum(1)).max(); st=min(1.,1.5/max(1e-9,M.err))
            while True:
                H=mul(mul(dag(G),expherm(st*y)),G); G2,R2,_=M._residual(H); n1=np.linalg.norm(R2)
                if n1<n0*(1-.1*st) or n1<tol: break
                st/=2
                if st<1e-3: break
            if st<1e-3:
                if M.err<1e-9 and n0<1e-7: M.res=n0; return n0      # rounding level reached: the correction, which is the error of log H, is negligible
                if not fresh: reuse=False; M.log.append(n0); continue
                raise NoConvergence("Newton's method stopped at the residual %.1e (wanted %.1e)"%(n0,tol))
            M.H,G,R,n0=H,G2,R2,n1; M.log.append(n0)
        raise NoConvergence("residual %.1e after %d steps"%(n0,itmax))
    def shift(M,dt):
        """tau -> tau + dt, with a first guess for the metric; solve() has to follow"""
        dt=np.asarray(dt,float); o=M.S.home==-1; E=expx(-(dt@M.chi)[o]); M.H=M.H.copy(); M.H[o]=mul(mul(dag(E),M.H[o]),E); M.tau=M.tau+dt; M._frames()
    def go(M,tau,step=.5):
        d=np.asarray(tau,float)-M.tau; n=int(np.ceil(abs(d).max()/step-1e-12))
        for _ in range(n): M.shift(d/n); M.solve()
        M.tau=np.asarray(tau,float).copy(); return M
    def state(M): return M.H.copy(),M.tau.copy()
    def restore(M,s): M.H=s[0].copy(); M.tau=s[1].copy(); M._frames()
    # functions on the moduli space
    def x(M):
        """x_kappa = h_kappa + (1/2 pi) int chi_kappa F = wind/2 - (1/4 pi) int grad chi_kappa . grad K, K = log |e_+|^2 for the symmetrized metric; real representatives, continuous in tau"""
        S=M.S; o=S.chart==-1; Hk=M.metric()[o]; s=(Hk[...,0,0]+Hk[...,1,1]).real/2; d=Hk[...,0,1].real; gK=(S.dz[o]*(.5*np.log((s+d)/(s-d)))).sum(1); return np.array([M.wind[j]/2-(S.area[o]*((S.dz[o]*M.chi[j][S.T[o]]).sum(1)*np.conj(gK)).real).sum()/np.pi for j in range(S.J)])
    def f0(M):
        """|f(0)| at the points P_kappa, coordinate zeta"""
        r=[]
        for j in range(M.S.J): b,c=M.bc(j,np.array([0j])); h=M.H[M.S.disc[j][0]]; f=np.array([[0,b[0]],[c[0],0]]); r.append(np.sqrt(np.trace(f@inv(h)@dag(f)@h).real))
        return np.array(r)
    def dx(M,cs=None,delta=.0025):
        """matrix d x_kappa(v_c) for the rows c of cs, by differences of solutions at tau +- delta c, which are solved for separately"""
        cs=np.eye(M.S.J) if cs is None else np.atleast_2d(cs); s=M.state(); D=[]
        for c in cs:
            q=[]
            for sg in(1,-1): M.restore(s); M.shift(sg*delta*c); M.solve(reuse=True); q.append(M.x())
            D.append((q[0]-q[1])/(2*delta))
        M.restore(s); return np.array(D).T
    def spectrum(M,k=4,area=None):
        """the k least eigenvalues of the operator L of the energy E(x) = |nabla x|^2+|[phi,x]|^2+|[phi^*,x]|^2 = 2|D''x|^2 on the trace free sections, for the area form dA of the charts (|dzeta|^2 on
        the discs, |ds|^2 outside; or area[t], one number for each triangle), as (k,) array, and the sections: coefficients (3n,k) of sigma_1, sigma_2, sigma_3 in the unitary frames G"""
        from scipy.sparse.linalg import eigsh,LinearOperator
        S=M.S; T=S.T; nt=len(T); Hk,X=M._corners(M.H); a0=np.zeros((1,nt,2,2),complex); N=np.zeros((nt,9,9),complex); rhs=np.zeros((1,nt,9),complex); e0=np.zeros((nt,1,1),complex); K=_kernels(); p=lambda a: a.ctypes.data
        if K is None: raise NotImplementedError("the spectrum needs the C kernels")
        K.hk_gram(nt,3,p(MID),p(S.dz),p(S.area),p(Hk),p(X),p(M.f),1,p(a0),p(N),p(rhs),p(e0)); A=M.pattern.assemble(2*N); m=np.repeat(np.bincount(T.ravel(),np.repeat((S.area if area is None else area)*2/3,3),S.n),3); w=1/np.sqrt(m); q=3*S.n
        F=Factor(M.pattern.assemble(2*N+1e-3*np.einsum('t,ab->tab',(S.area if area is None else area)*2/3,np.eye(9))),kind='spd')      # shifted by -1e-3, so that it stays positive definite
        op=LinearOperator((q,q),matvec=lambda v: F.solve(v.ravel()/w,tol=1e-9)/w,dtype=complex); mu,V=eigsh(op,k=k,which='LM',tol=1e-9); V=V*w[:,None]; lam=1/mu-1e-3; o=np.argsort(lam); return lam[o],V[:,o]
    def tangent(M,cs=None):
        """harmonic representatives (a,psi) of the fields v_c = [(dbar g_c T,0)], c the rows of cs. Returns the matrices gram[p,q] = <v_p,v_q>, adot[p,q] = -int dg_p ^ Adot(v_q),
        taut[p,q] = -int dg_p ^ Im tr(T^* a_q), integrals over C; (e:E3) of the paper says 2 pi sum_k c_pk dx_k(v_q) = gram + adot - taut"""
        S=M.S; T=S.T; nt=len(T); cs=np.eye(S.J) if cs is None else np.atleast_2d(np.asarray(cs,float)); nc=len(cs); o=S.chart==-1; Hk,X=M._corners(M.H); g=cs@M.chi; gz=np.einsum('tk,ctk->ct',S.dzb,g[:,T]); gz[:,~o]=0; a0=np.ascontiguousarray(gz[:,:,None,None]*SX)
        N=np.zeros((nt,9,9),complex); rhs=np.zeros((nc,nt,9),complex); e0=np.zeros((nt,nc,nc),complex)
        if M.K is not None: p=lambda a: a.ctypes.data; M.K.hk_gram(nt,3,p(MID),p(S.dz),p(S.area),p(Hk),p(X),p(M.f),nc,p(a0),p(N),p(rhs),p(e0))
        else:
            Hq=np.einsum('qk,tkij->tqij',MID,Hk); x=X.reshape(nt,9,2,2); w=np.repeat(MID,3,1); db=np.repeat(S.dzb,3,1)
            for q in range(3):
                Gq=chol(Hq[:,q]); Gi=inv(Gq); U=lambda A: mul(mul(Gq[:,None],A),Gi[:,None]); L=np.concatenate([(db[:,:,None,None]*U(x)).reshape(nt,9,4),(w[q][:,None,None]*U(mul(M.f[:,q,None],x)-mul(x,M.f[:,q,None]))).reshape(nt,9,4)],2); F=U(np.moveaxis(a0,0,1)).reshape(nt,nc,4); c=2*S.area/3
                N+=np.einsum('t,tai,tbi->tab',c,L.conj(),L,optimize=True); rhs+=np.einsum('t,tai,tci->cta',c,L[:,:,:4].conj(),F,optimize=True); e0+=np.einsum('t,tci,tdi->tcd',c,F.conj(),F,optimize=True)
        i=(3*T[:,:,None]+np.arange(3)).reshape(nt,9); b=np.stack([np.bincount(i.ravel(),r.real.ravel(),3*S.n)+1j*np.bincount(i.ravel(),r.imag.ravel(),3*S.n) for r in rhs],1); y=-Factor(M.pattern.assemble(N),kind='spd').solve(b)
        E=y[i]; NE=np.einsum('tab,tbc->tac',N,E); gram=(e0.sum(0)+np.einsum('pta,taq->pq',rhs.conj(),E)+np.einsum('tap,qta->pq',E.conj(),rhs)+np.einsum('tap,taq->pq',E.conj(),NE)).real     # full energy, not only at the minimum
        Ho=Hk[o]; Tst=mul(mul(inv(Ho),SX),Ho); nT=np.einsum('ij,tkji->tk',SX,Tst).real; ep=np.array([1,1])/np.sqrt(2); np2=np.einsum('i,tkij,j->tk',ep,Ho,ep).real; Hq=np.einsum('qk,tkij->tqij',MID,Ho); Tq=mul(mul(inv(Hq),SX),Hq).mean(1); ar=S.area[o]; ad=np.zeros((nc,nc)); tt=np.zeros((nc,nc))
        for q in range(nc):
            sk=np.einsum('tkm,tkmij->tkij',E[:,:,q].reshape(nt,3,3)[o],X[o]); a=a0[q][o]+np.einsum('tk,tkij->tij',S.dzb[o],sk); Td=mul(SX,sk)-mul(sk,SX); Be=np.einsum('tkij,j->tki',.5*mul(Td,SX),ep); kd=2*np.einsum('i,tkij,tkj->tk',ep,Ho,Be).real/np2-np.einsum('tkij,tkji->tk',Td,Tst).real/(2+nT); kz=(S.dz[o]*kd).sum(1)
            t1=np.einsum('ij,tji->t',SX,a); t2=np.einsum('tij,tji->t',Tq,a)
            for p in range(nc): gp=np.conj(gz[p][o]); ad[p,q]=(ar*(np.imag(2j*t1*gp)-2*(gp*np.conj(kz)).real)).sum(); tt[p,q]=(ar*np.imag(2j*t2*gp)).sum()
        return gram,ad,tt
