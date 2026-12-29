# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (a conjecture of Hausel). It has nothing to do with cryptography, code-breaking or security.
# Referee's own test of five-points.md, Lemma 4.4 / Prop. 4.6: Hodge Laplacian on anti-self-dual 2-forms of W_t
# (Gibbons-Hawking, period 1 in x, centres x=+-x0 on Z=0, V=V1+V2+m), Dirichlet condition at |Z|=t. NOT restricted to the radial part.
# psi-invariant forms w=tau^(dpsi+A)-V*tau:  lambda = int(|curl tau|^2+|V^-2 div(V^2 tau)|^2)/int V|tau|^2 d^3X.
# (Modes n>0 in psi: lambda >= const n^2 inf V by formula (4.1) of the text, not computed.)
# Fourier modes j in arg Z; parity under the inversion x->-x: 'even' = the parity of G_t. Biquadratic elements on a mesh graded
# to the axis, to the centre and to infinity. G_t (exactly closed) is added to the trial space and split off exactly;
# so the numbers are upper bounds of the 2nd, 3rd.. eigenvalue (sector j=0 polar even), of the 1st, 2nd.. in the other sectors.
# For an anti-self-dual form the absolute condition i_nu w=0 already gives w=0 on the boundary, i.e. the Dirichlet condition.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, sys
from scipy.special import k0,k1
E=np.euler_gamma; NS=20
def hz(k): # sum_{n>NS} n^-k
    n=np.arange(NS+1,4000.); return (n**-k).sum()+4000.**(1-k)/(k-1)-.0+.5*4000.**(-k)
Z3,Z5,Z7=hz(3),hz(5),hz(7)
def S(r,x):
    """regularized sum over n of 1/sqrt(r^2+(x+n)^2), normalized to -2 log r at infinity; value, d_r, d_x"""
    r,x=np.broadcast_arrays(r,x); x=x-np.round(x); v=np.zeros(r.shape); vr=v.copy(); vx=v.copy()
    f=r>=.5; R,X=r[f],x[f]; a=-2*np.log(R); b=-2/R; c=np.zeros_like(R)
    for m in range(1,13):
        q=2*np.pi*m; a+=4*k0(q*R)*np.cos(q*X); b-=4*q*k1(q*R)*np.cos(q*X); c-=4*q*k0(q*R)*np.sin(q*X)
    v[f],vr[f],vx[f]=a,b,c
    g=~f; R,X=r[g],x[g]; a=np.zeros_like(R); b=a.copy(); c=a.copy()
    for n in range(-NS,NS+1):
        d=np.sqrt(R*R+(X+n)**2); a+=1/d; b-=R/d**3; c-=(X+n)/d**3
        if n: a-=1/abs(n)
    a+=2*Z3*(X**2-R**2/2)+2*Z5*(X**4-3*X**2*R**2+.375*R**4)+2*Z7*(X**6-7.5*X**4*R**2+5.625*X**2*R**4-.3125*R**6)
    b+=2*Z3*(-R)+2*Z5*(-6*X**2*R+1.5*R**3)+2*Z7*(-15*X**4*R+22.5*X**2*R**3-1.875*R**5)
    c+=2*Z3*(2*X)+2*Z5*(4*X**3-6*X*R**2)+2*Z7*(6*X**5-30*X**3*R**2+11.25*X*R**4)
    v[g],vr[g],vx[g]=a-2*(np.log(2)-E),b,c
    return v,vr,vx
# test of S: both formulas at r=.5, and harmonicity is implied
e=1e-9; t1=S(np.array([.5]),np.array([.23])); t2=S(np.array([.5-e]),np.array([.23])); assert max(abs(p-q)[0] for p,q in zip(t1,t2))<1e-7
def pot(r,x,x0,t,m):
    c=1/(4*np.pi); a=S(r,x-x0); b=S(r,x+x0); L=np.log(t)/(2*np.pi)
    V1=[c*a[0]+L,c*a[1],c*a[2]]; V2=[c*b[0]+L,c*b[1],c*b[2]]
    V=[V1[0]+V2[0]+m,V1[1]+V2[1],V1[2]+V2[2]]; F=[V1[k]-V2[k] for k in range(3)]
    return V,F
def geo(a,b,h):  # logarithmic mesh
    n=max(2,int(np.ceil(np.log(b/a)/h))); return np.geomspace(a,b,n+1)
def meshes(t,x0,h):
    s=1e-3/np.log(t+3)
    r=np.concatenate([[0],geo(s,RC,h),geo(RC,t,h)[1:]])   # RC is a node
    def side(L): return np.concatenate([[0],geo(s,L,h)])
    x=np.unique(np.concatenate([x0-side(x0),x0+side(.5-x0)])); x[0],x[-1]=0.,.5
    return r,x
RC=8.  # for |Z|>=RC trial forms are taken independent of x (x-dependent parts cost (2 pi)^2, i.e. (2 pi t)^2 in the units used;
       # the space of trial forms becomes smaller, so the numbers stay upper bounds); this avoids cancellations of size t^2.
gp,gw=np.polynomial.legendre.leggauss(5); gp=(gp+1)/2; gw=gw/2
B=np.array([(1-gp)*(1-2*gp),4*gp*(1-gp),gp*(2*gp-1)]); dB=np.array([4*gp-3,4-8*gp,4*gp-1])
def solve(t,x0,m,j,par,kind,h,nev=4,wantmass=(.1,.01,.001)):
    r,x=meshes(t,x0,h); nr,nx=len(r)-1,len(x)-1; Nr,Nx=2*nr+1,2*nx+1
    hr,hx=np.diff(r),np.diff(x)
    ir,ix=[q.ravel() for q in np.meshgrid(np.arange(nr),np.arange(nx),indexing='ij')]; ne=len(ir)
    q1,q2=[q.ravel() for q in np.meshgrid(np.arange(5),np.arange(5),indexing='ij')]
    R=r[ir][:,None]+hr[ir][:,None]*gp[q1]; X=x[ix][:,None]+hx[ix][:,None]*gp[q2]; W=(hr[ir]*hx[ix])[:,None]*(gw[q1]*gw[q2])*R
    V,F=pot(R,X,x0,t,m); lr,lx=V[1]/V[0],V[2]/V[0]
    a1,a2=[q.ravel() for q in np.meshgrid(np.arange(3),np.arange(3),indexing='ij')]
    N=(B[a1][:,q1]*B[a2][:,q2])[None]*np.ones((ne,1,1))
    Nr_=(dB[a1][:,q1]*B[a2][:,q2])[None]/hr[ir][:,None,None]; Nx_=(B[a1][:,q1]*dB[a2][:,q2])[None]/hx[ix][:,None,None]
    far=r[ir]>=RC*(1-1e-12); Nx_[far]=0.
    O=np.zeros_like(N); iR=(1/R)[:,None,:]; Lr,Lx=lr[:,None,:],lx[:,None,:]
    # fields a (rho), b (phi), c (x). operators: curl_rho, curl_phi, curl_x, div
    ops=[[O,-Nx_,-j*N*iR],[Nx_,O,-Nr_],[j*N*iR,Nr_+N*iR,O],[Nr_+N*iR+2*Lr*N,j*N*iR,Nx_+2*Lx*N]]
    if kind=='polar': fl=[0,2]; ops=[ops[1],ops[3]]
    elif kind=='toroidal': fl=[1]; ops=[ops[0],ops[2]]
    else: fl=[0,1,2]
    nf=len(fl); node=(2*ir[:,None]+a1)*Nx+(2*ix[:,None]+a2); dof=np.concatenate([node*nf+k for k in range(nf)],1)
    Ke=0
    for o in ops:
        G=np.concatenate([o[k] for k in fl],1); Ke=Ke+np.einsum('eaq,eq,ebq->eab',G,W,G,optimize=True)
    m0=np.einsum('eaq,eq,ebq->eab',N,W*V[0],N,optimize=True); Me=np.zeros_like(Ke)
    for k in range(nf): Me[:,9*k:9*k+9,9*k:9*k+9]=m0
    nd=Nr*Nx*nf; I=np.repeat(dof,9*nf,1).ravel(); Jj=np.tile(dof,(1,9*nf)).ravel()
    K=sp.csc_matrix((Ke.ravel(),(I,Jj)),(nd,nd)); M=sp.csc_matrix((Me.ravel(),(I,Jj)),(nd,nd))
    # conditions: w=0 at rho=t; axis; parity at x=0, x=1/2
    n_r,n_x=np.divmod(np.arange(Nr*Nx),Nx); fix=np.zeros((Nr*Nx,nf),bool); fix[n_r==Nr-1]=True
    T=None; ax=n_r==0; ends=(n_x==0)|(n_x==Nx-1)
    for k,f in enumerate(fl):
        if (par=='even')==(f!=2): fix[ends,k]=True     # even: tau_rho,tau_phi odd in x; odd: tau_x odd in x
        if f==2:
            if j>0: fix[ax,k]=True
        elif j!=1: fix[ax,k]=True
    rn=np.empty(Nr); rn[::2]=r; rn[1::2]=(r[1:]+r[:-1])/2; tie=rn[n_r]>=RC*(1-1e-12)
    for k,f in enumerate(fl):
        if (par=='even')==(f!=2): fix[tie,k]=True          # odd in x: 0
        else: fix[tie&(n_x>0),k]=True                      # even in x: one unknown per circle
    P=sp.identity(nd,format='csc')
    tn=np.flatnonzero(tie&(n_x>0)); rows=np.concatenate([tn*nf+k for k in range(nf)]); cols=np.concatenate([(tn-n_x[tn])*nf+k for k in range(nf)])
    P=(P+sp.csc_matrix((np.ones(len(rows)),(rows,cols)),(nd,nd))).tocsc()
    if j==1:  # a+b=0 on the axis: b -> -a
        ia=np.flatnonzero(ax)*nf; P=P.tolil()
        for i in ia:
            P[i+1,i]=-1; fix[(i//nf),1]=True
        P=P.tocsc()
    free=np.flatnonzero(~fix.ravel()); P=P[:,free]; K=(P.T@K@P).tocsc(); M=(P.T@M@P).tocsc()
    G=None
    if j==0 and kind=='polar' and par=='even':
        # tau_G = d(F/V)
        gr=(F[1]-F[0]*lr)/V[0]; gx=(F[2]-F[0]*lx)/V[0]; MGG=(W*V[0]*(gr**2+gx**2)).sum()
        me=np.concatenate([np.einsum('eaq,eq->ea',N,W*V[0]*g) for g in (gr,gx)],1)
        mg=P.T@np.bincount(dof.ravel(),me.ravel(),nd); G=(mg,MGG,(W*V[0]*(gr**2+gx**2))[R<=10].sum()/MGG)
    lu=sla.splu(K+0*M); n=K.shape[0]
    def mm(v):
        y=M@v
        if G is not None: y=y-G[0]*(G[0]@v)/G[1]
        return y
    A=sla.LinearOperator((n,n),lambda v:mm(lu.solve(mm(v)))); 
    # eigenvalues mu=1/lambda of K^-1 M'
    d=np.sqrt(M.diagonal()); L=sla.splu(M,permc_spec='MMD_AT_PLUS_A') if False else None
    mu,U=sla.eigsh(K,k=nev,M=sla.LinearOperator((n,n),mm),sigma=0,OPinv=sla.LinearOperator((n,n),lu.solve),which='LM')
    o=np.argsort(mu); lam=mu[o]; U=U[:,o]
    # mass of the first form in |Z|<=eps t and in |Z|<=1 and near the centre
    u=(P@U[:,0]); den=np.zeros(R.shape); tot=[]
    for k in range(nf): tot.append(np.einsum('eaq,ea->eq',N,u[(node*nf+k)]))
    if G is not None:
        cG=(G[0]@U[:,0])/G[1]
        tot[0]=tot[0]-cG*gr; tot[1]=tot[1]-cG*gx
    den=W*V[0]*sum(q**2 for q in tot); den/=den.sum()
    mass=[den[R<=e*t].sum() for e in wantmass]+[den[R<=1].sum()]
    return lam*t*t,mass,n,G
def solve_flux(t,x0,m,h,nev=4,wantmass=(.1,.01,.001)):
    '''sector j=0 polar odd with the flux form. Trial space: tau=b(rho)/(rho V^2) d rho for rho>=RC (b in quadratic elements),
    continued into rho<=RC by the exactly closed form b(RC)*pi*d(-1/V)  [H=const in Lemma 4.4 (iii)], plus all biquadratic fields in rho<RC.
    Nodal elements alone cannot represent this form with an energy O(t^-2) (they give 9.02 instead of the values below).'''
    r,x=meshes(t,x0,h); kc=int(np.argmin(abs(r-RC))); ri=r[:kc+1]; ro=r[kc:]
    # inner part: standard elements on ri x x, zero at rho=RC
    nr,nx=len(ri)-1,len(x)-1; Nr,Nx=2*nr+1,2*nx+1; hr,hx=np.diff(ri),np.diff(x)
    ir,ix=[q.ravel() for q in np.meshgrid(np.arange(nr),np.arange(nx),indexing='ij')]; ne=len(ir)
    q1,q2=[q.ravel() for q in np.meshgrid(np.arange(5),np.arange(5),indexing='ij')]
    R=ri[ir][:,None]+hr[ir][:,None]*gp[q1]; X=x[ix][:,None]+hx[ix][:,None]*gp[q2]; W=(hr[ir]*hx[ix])[:,None]*(gw[q1]*gw[q2])*R
    V,F=pot(R,X,x0,t,m); lr,lx=V[1]/V[0],V[2]/V[0]
    a1,a2=[q.ravel() for q in np.meshgrid(np.arange(3),np.arange(3),indexing='ij')]
    N=(B[a1][:,q1]*B[a2][:,q2])[None]*np.ones((ne,1,1)); Nr_=(dB[a1][:,q1]*B[a2][:,q2])[None]/hr[ir][:,None,None]; Nx_=(B[a1][:,q1]*dB[a2][:,q2])[None]/hx[ix][:,None,None]
    iR=(1/R)[:,None,:]; ops=[[Nx_,-Nr_],[Nr_+N*iR+2*lr[:,None,:]*N,Nx_+2*lx[:,None,:]*N]]
    node=(2*ir[:,None]+a1)*Nx+(2*ix[:,None]+a2); dof=np.concatenate([2*node,2*node+1],1); nd=2*Nr*Nx; Ke=0
    for o in ops:
        g=np.concatenate(o,1); Ke=Ke+np.einsum('eaq,eq,ebq->eab',g,W,g,optimize=True)
    m0=np.einsum('eaq,eq,ebq->eab',N,W*V[0],N,optimize=True); Me=np.zeros_like(Ke); Me[:,:9,:9]=m0; Me[:,9:,9:]=m0
    I=np.repeat(dof,18,1).ravel(); J=np.tile(dof,(1,18)).ravel()
    K=sp.csc_matrix((Ke.ravel(),(I,J)),(nd,nd)); M=sp.csc_matrix((Me.ravel(),(I,J)),(nd,nd))
    n_r,n_x=np.divmod(np.arange(Nr*Nx),Nx); fix=np.zeros((Nr*Nx,2),bool); fix[n_r==Nr-1]=True; fix[n_r==0,0]=True; fix[(n_x==0)|(n_x==Nx-1),1]=True
    free=np.flatnonzero(~fix.ravel()); K,M=K[free][:,free],M[free][:,free]
    ur,ux=np.pi*V[1]/V[0]**2,np.pi*V[2]/V[0]**2; ur,ux=-ur,-ux      # -> 1/(rho V^2) at rho=RC, since rho V_rho=-1/pi
    me=np.concatenate([np.einsum('eaq,eq->ea',N,W*V[0]*g) for g in (ur,ux)],1); mu_=np.bincount(dof.ravel(),me.ravel(),nd)[free]; muu=(W*V[0]*(ur**2+ux**2)).sum()
    # outer part in b, x-length 1/2
    no=len(ro)-1; ho=np.diff(ro); Rq=ro[:-1][:,None]+ho[:,None]*gp; Wq=ho[:,None]*gw*.5; Vq=np.log(t/Rq)/np.pi+m
    kb=np.einsum('aq,eq,bq->eab',dB,Wq/(Rq*Vq**4)/ho[:,None]**2,dB); mb=np.einsum('aq,eq,bq->eab',B,Wq/(Rq*Vq**3),B)
    db=2*np.arange(no)[:,None]+np.arange(3); nb=2*no   # last node (rho=t) removed: b=0
    I=np.repeat(db,3,1).ravel(); J=np.tile(db,(1,3)).ravel()
    Kb=sp.csc_matrix((kb.ravel(),(I,J)),(nb+1,nb+1))[:nb,:nb]; Mb=sp.lil_matrix(sp.csc_matrix((mb.ravel(),(I,J)),(nb+1,nb+1))[:nb,:nb]); Mb[0,0]+=muu
    e0=sp.csc_matrix((np.ones(1),([0],[0])),(nb,1)); C=sp.csc_matrix(mu_[:,None])@e0.T
    KK=sp.block_diag([K,Kb],format='csc'); MM=sp.bmat([[M,C],[C.T,Mb.tocsc()]],format='csc'); n=KK.shape[0]
    rb=np.empty(nb+1); rb[::2]=ro; rb[1::2]=(ro[1:]+ro[:-1])/2; Sc=sp.diags(np.concatenate([np.ones(len(free)),rb[:nb]])).tocsc()  # scaling of the unknowns
    KK=(Sc@KK@Sc).tocsc(); MM=(Sc@MM@Sc).tocsc()
    lu=sla.splu(KK); mu,U=sla.eigsh(KK,k=nev,M=MM,sigma=0,OPinv=sla.LinearOperator((n,n),lu.solve),which='LM'); o=np.argsort(mu); lam=mu[o]; v=Sc@U[:,o[0]]
    full=np.zeros(nd); full[free]=v[:len(free)]; b=np.append(v[len(free):],0.)
    f0=np.einsum('eaq,ea->eq',N,full[2*node])+b[0]*ur; f1=np.einsum('eaq,ea->eq',N,full[2*node+1])+b[0]*ux
    di=W*V[0]*(f0**2+f1**2); do=Wq/(Rq*Vq**3)*np.einsum('aq,ea->eq',B,b[db])**2; T=di.sum()+do.sum()
    mass=[(di[R<=e*t].sum()+do[Rq<=e*t].sum())/T for e in wantmass]+[(di[R<=1].sum())/T]
    return lam*t*t,mass,n
if __name__=='__main__':
    x0=.2; m=1.
    print(f"x0={x0}, m={m}. Columns: t | t^2*eigenvalues (after removal of G_t in the first sector) | mass of the lowest form in |Z|<=.1t,.01t,.001t | in |Z|<=1 | unknowns")
    for (j,kind,par) in [(0,'polar','even'),(0,'polar','odd'),(0,'toroidal','even'),(0,'toroidal','odd'),(1,'','even'),(1,'','odd'),(2,'','even'),(2,'','odd')]:
        print(f"sector j={j} {kind} {par}"+("  [NOT the true values: nodal elements lock against the flux form d(1/V); see the flux table below]" if (kind,par)==('polar','odd') else ""),flush=True)
        for t in (10.,1e2,1e4,1e6,1e8,1e12):
            lam,ms,n,G=solve(t,x0,m,j,par,kind,.35)
            print(f"  {t:.0e} | "+" ".join(f"{z:9.4f}" for z in lam)+" | "+" ".join(f"{z:.4f}" for z in ms[:3])+f" | {ms[3]:.1e} | {n}"+("" if G is None else f" | |G_t|^2 = {8*np.pi*G[1]:.6f}"),flush=True)
    print("sector j=0 polar odd, trial space with the flux form (this is the correct value for this sector); last columns: mass times log^2(1/eps)")
    for (x0_,m_) in [(.2,1.),(.02,1.),(.45,1.),(.2,10.)]:
        for t in (1e2,1e3,1e4,1e6,1e8):   # beyond 1e8 the energy t^-2 of the flux form is below double precision
            lam,ms,n=solve_flux(t,x0_,m_,.35)
            print(f"  x0={x0_} m={m_} {t:.0e} | "+" ".join(f"{z:9.4f}" for z in lam)+" | "+" ".join(f"{z:.4f}" for z in ms[:3])+f" | {ms[3]:.1e} | {n} | "+" ".join(f"{z*np.log(e)**2:.2f}" for z,e in zip(ms,(.1,.01,.001))),flush=True)
    print("   refinement h=.7,.5,.35,.25 at t=1e8:",*[f"{solve_flux(1e8,.2,1.,h)[0][0]:.5f}" for h in (.7,.5,.35,.25)])
    print("asymmetric and close centres, m larger (t=1e4 and 1e8; lowest two eigenvalues, masses in .1t,.01t,.001t; 'polar odd' again without the flux form):")
    for (x0,m) in [(.02,1.),(.45,1.),(.2,10.)]:
        for (j,kind,par) in [(0,'polar','even'),(0,'polar','odd'),(1,'','even'),(1,'','odd')]:
            out=[]
            for t in (1e4,1e8):
                lam,ms,n,G=solve(t,x0,m,j,par,kind,.35); out.append(f"{t:.0e}: "+" ".join(f"{z:.4f}" for z in lam[:2])+" ; "+" ".join(f"{z:.4f}" for z in ms[:3]))
            print(f"  x0={x0} m={m} j={j} {kind} {par} | "+" | ".join(out),flush=True)
    print("refinement of the mesh, sector j=0 polar odd and j=1 even, t=1e8, h=.7,.5,.35,.25 ('polar odd' without the flux form):")
    for (j,kind,par) in [(0,'polar','odd'),(1,'','even')]:
        print("  ",j,kind,par,*[f"{solve(1e8,.2,1.,j,par,kind,h)[0][0]:.4f}" for h in (.7,.5,.35,.25)])
