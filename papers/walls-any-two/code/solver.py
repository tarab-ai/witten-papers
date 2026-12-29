# Mathematics, differential geometry and partial differential equations: calibrated (associative) three-folds in flat seven-space that describe domain walls between vacua of a
# supersymmetric gauge theory (Witten, hep-th/9706109, section 4). Nothing here concerns cryptography, security or code-breaking.
"""One core at the origin, real parameter l in (0,1/2], symmetric in x and h.  Unknowns g, lam = ln|a_+/a_-| on the quarter of D_R (round disc of radius L=sqrt(R^2-2) in (x,eta=2 sinh(h/a))):
 Discretisation: (I) central differences at the nodes; (II) finite volumes (flux through cell edges, so the flux of j is conserved exactly on the grid and constants in lam are exact).
 (I)  a Lap g + det D^2 g = 2 cosh(lam)|grad g|,   (II) div(A grad lam + 2 sinh(lam) n) = -2 pi a (1-2l) delta_0,  A = aI + cof D^2 g.
 Polar grid r = exp(s) (uniform in s, geometric), angle phi clustered at 0 (the channel |h| < a at large x).  Second-order differences in the computational coordinates, Newton with sparse LU.
 Outer data: g = c - R*sg, lam = lam0(boundary point)."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
def d1(n,d,par0=None,par1=None):
    """central first and second difference on a uniform grid; par0/par1 = +1: even reflection at the end node, None: one-sided/unused rows"""
    D=sp.lil_matrix((n,n)); E=sp.lil_matrix((n,n))
    for i in range(1,n-1): D[i,i-1]=-.5/d; D[i,i+1]=.5/d; E[i,i-1]=1/d**2; E[i,i]=-2/d**2; E[i,i+1]=1/d**2
    if par0: E[0,0]=-2/d**2; E[0,1]=2/d**2
    else: D[0,0:3]=np.array([-1.5,2,-.5])/d; E[0,0:3]=np.array([1,-2,1])/d**2
    if par1: E[n-1,n-1]=-2/d**2; E[n-1,n-2]=2/d**2
    else: D[n-1,n-3:]=np.array([.5,-2,1.5])/d; E[n-1,n-3:]=np.array([1,-2,1])/d**2
    return D.tocsr(),E.tocsr()
class Wall:
    def __init__(s,a,l,R,Ns=160,Nf=60,rmin=1e-3,w=None):
        s.a,s.l,s.R=a,l,R; L=np.sqrt(R*R-2); s.L=L; s.Ns,s.Nf=Ns,Nf; S=np.linspace(np.log(rmin),np.log(L),Ns); ds=S[1]-S[0]; s.ds=ds
        # phi(z), 0<=z<=1: phi' = c exp(-K(1+cos pi z)/2), even about both ends; smallest spacing (at phi=0) is ~ pi/2 e^{-K}/Nf * const
        z=np.linspace(0,1,Nf); dz=z[1]-z[0]; K=np.log(max(L,2.7)) if w is None else w
        xx,ww=np.polynomial.legendre.leggauss(12); q=lambda t: np.exp(-K*(1+np.cos(np.pi*t))/2)
        inc=np.array([np.sum(ww*q(z0+dz*(xx+1)/2))*dz/2 for z0 in z[:-1]]); cum=np.r_[0,np.cumsum(inc)]; c0=np.pi/2/cum[-1]; ph=c0*cum; ph[-1]=np.pi/2; p1=c0*q(z); p2=p1*K*np.pi*np.sin(np.pi*z)/2
        Ds,Dss=d1(Ns,ds); Dz,Dzz=d1(Nf,dz,1,1); I1,I2=sp.identity(Ns),sp.identity(Nf)
        r=np.repeat(np.exp(S),Nf); p=np.tile(ph,Ns); P1=np.tile(p1,Ns); P2=np.tile(p2,Ns); dg=sp.diags
        A_s=sp.kron(Ds,I2).tocsr(); A_ss=sp.kron(Dss,I2).tocsr(); Bz=sp.kron(I1,Dz).tocsr(); Bzz=sp.kron(I1,Dzz).tocsr(); M=sp.kron(Ds,Dz).tocsr()
        Fp=dg(1/P1)@Bz; Fpp=dg(1/P1**2)@Bzz-dg(P2/P1**3)@Bz; Fsp=dg(1/P1)@M; s.As,s.Fp=A_s,Fp
        c,sn=np.cos(p),np.sin(p); x=r*c; e=r*sn
        X=dg(c/r)@A_s-dg(sn/r)@Fp; Y=dg(sn/r)@A_s+dg(c/r)@Fp
        # second derivatives in (x,eta): with F_rr = (F_ss-F_s)/r^2 etc.
        r2=r*r; Frr=dg(1/r2)@(A_ss-A_s); Q=dg(1/r2)@(A_s+Fpp); Z=dg(1/r2)@(Fsp-Fp)
        XX=dg(c*c)@Frr+dg(sn*sn)@Q-dg(2*c*sn)@Z; YY=dg(sn*sn)@Frr+dg(c*c)@Q+dg(2*c*sn)@Z; XY=dg(c*sn)@(Frr-Q)+dg(c*c-sn*sn)@Z
        s.x,s.eta,s.r,s.phi=x,e,r,p; s.h=a*np.arcsinh(e/2); eh=np.sqrt(4+e*e)/a; ehh=e/a**2
        s.Dx=X.tocsr(); s.Dh=(dg(eh)@Y).tocsr(); s.Dxx=XX.tocsr(); s.Dxh=(dg(eh)@XY).tocsr(); s.Dhh=(dg(eh**2)@YY+dg(ehh)@Y).tocsr()
        xs,xz=r*c,-r*sn*P1; hs=e/eh; hz=r*c*P1/eh; wz=np.full(Nf,dz); wz[0]=wz[-1]=dz/2; s.wz=wz; s.W=np.tile(wz,Ns)*ds*(xs*hz-xz*hs)  # cell areas in the (x,h) plane
        av=lambda n: sp.diags([.5*np.ones(n-1),.5*np.ones(n-1)],[0,1],shape=(n-1,n)); df=lambda n,d: sp.diags([-np.ones(n-1)/d,np.ones(n-1)/d],[0,1],shape=(n-1,n))
        def half(Mx,Cs,Cz,kind):                         # jets of (f,lam) at the half points, and the edge normal
            Xs,Xz,Hs,Hz=Mx@xs,Mx@xz,Mx@hs,Mx@hz; det=Xs*Hz-Xz*Hs; gx=dg(Hz/det)@Cs-dg(Hs/det)@Cz; gh=-dg(Xz/det)@Cs+dg(Xs/det)@Cz; h=Mx@s.h
            Nx,Nh=(Hz*np.tile(wz,Ns-1),-Xz*np.tile(wz,Ns-1)) if kind=='S' else (-Hs*ds,Xs*ds)
            return dict(ops=[M.tocsr() for M in (gx,gh,Mx@s.Dxx,Mx@s.Dxh,Mx@s.Dhh,Mx,gx,gh)],add=[0,np.sinh(2*h/a),0,0,2/a*np.cosh(2*h/a),0,0,0],Nx=Nx,Nh=Nh)
        Ms=sp.kron(av(Ns),I2).tocsr(); Mz=sp.kron(I1,av(Nf)).tocsr()
        s.edges=[(half(Ms,sp.kron(df(Ns,ds),I2).tocsr(),Ms@Bz,'S'),sp.vstack([sp.csr_matrix((Nf,(Ns-1)*Nf)),sp.kron(df(Ns-1,1.),I2),sp.csr_matrix((Nf,(Ns-1)*Nf))]).tocsr()),
                 (half(Mz,Mz@A_s,sp.kron(I1,df(Nf,dz)).tocsr(),'Z'),sp.kron(I1,sp.vstack([sp.csr_matrix(([1.],([0],[0])),shape=(1,Nf-1)),df(Nf-1,1.),sp.csr_matrix(([-1.],([0],[Nf-2])),shape=(1,Nf-1))])).tocsr())]
        s.scale=r**2/(1+r**2)
        s.c=a/4*(e*e+2); s.ch=np.sinh(2*s.h/a); s.chh=2/a*np.cosh(2*s.h/a); s.N=Ns*Nf; s.C=np.cosh(2*s.h/a)
        s.inner=np.arange(Nf); s.outer=np.arange(s.N-Nf,s.N); m=np.ones(s.N,bool); m[s.inner]=0; m[s.outer]=0; s.mid=np.where(m)[0]
        ax=np.isclose(p,0); s.axis0=ax; s.axis1=np.isclose(p,np.pi/2)
    def jets(s,y):
        f,la=y[:s.N],y[s.N:]           # g = c + f
        return [s.Dx@f,s.Dh@f+s.ch,s.Dxx@f,s.Dxh@f,s.Dhh@f+s.chh,la,s.Dx@la,s.Dh@la,s.Dxx@la,s.Dxh@la,s.Dhh@la]
    def eq1(s,J):
        a=s.a; gx,gh,gxx,gxh,ghh,la=J[:6]; G=np.sqrt(gx*gx+gh*gh+1e-300); return (a*(gxx+ghh)+gxx*ghh-gxh**2-2*np.cosh(la)*G)/s.C
    def flux(s,J,e):
        """flux of j = A grad lam + 2 sinh(lam) n through the edges"""
        a=s.a; gx,gh,gxx,gxh,ghh,la,lx,lh=J; G=np.sqrt(gx*gx+gh*gh+1e-300); q=2*np.sinh(la)/G
        return ((a+ghh)*lx-gxh*lh+q*gx)*e['Nx']+(-gxh*lx+(a+gxx)*lh+q*gh)*e['Nh']
    def ejets(s,y,e): f,la=y[:s.N],y[s.N:]; return [M@(f if k<5 else la)+c for k,(M,c) in enumerate(zip(e['ops'],e['add']))]
    def inc(s,gxx,ghh):
        """increment of -(1-2l) ln|z|_A between the first two rings (local model at the core), A = diag(a+g_hh, a+g_xx)"""
        i=s.inner; j=i+s.Nf; x,h,x1,h1=s.x[i],s.h[i],s.x[j],s.h[j]; X,H=s.a+gxx,s.a+ghh
        return -(1-2*s.l)*.5*(np.log(x1*x1*X+h1*h1*H)-np.log(x*x*X+h*h*H))
    def residual(s,y,data):
        N=s.N; J=s.jets(y); f,la=y[:N],y[N:]; Nf=s.Nf; i=s.inner; o=s.outer; j=i+Nf
        F2=sum(D@s.flux(s.ejets(y,e),e) for e,D in s.edges)/s.W/s.C*s.scale
        F=np.concatenate([s.eq1(J),F2]); g=f+s.c; E=np.exp(2*s.ds); F[i]=((g[i+2*Nf]-g[i+Nf])-E*(g[i+Nf]-g[i]))/s.r[0]**2
        F[N+i]=la[j]-la[i]-s.inc(J[2][j],J[4][j]); F[o]=f[o]-data[0]; F[N+o]=la[o]-data[1]
        return F
    def jac(s,y,data):
        N=s.N; J=s.jets(y); Dxx,Dhh=s.Dxx,s.Dhh; ops=[s.Dx,s.Dh,Dxx,s.Dxh,Dhh,sp.identity(N,format='csr')]; bl=[[0,0],[0,0]]; m=np.ones(N); m[s.inner]=0; m[s.outer]=0; dg=sp.diags; Mk=dg(m)
        for k in range(6):
            JJ=[np.array(v,complex) for v in J]; JJ[k]=JJ[k]+1e-30j; b=0 if k<5 else 1; bl[0][b]=bl[0][b]+Mk@dg(s.eq1(JJ).imag/1e-30)@ops[k]
        for e,D in s.edges:
            Je=s.ejets(y,e); DD=dg(m*s.scale/s.W/s.C)@D
            for k in range(8):
                JJ=[np.array(v,complex) for v in Je]; JJ[k]=JJ[k]+1e-30j; b=0 if k<5 else 1; bl[1][b]=bl[1][b]+DD@(dg(s.flux(JJ,e).imag/1e-30)@e['ops'][k])
        Nf=s.Nf; i=s.inner; o=s.outer; E=np.exp(2*s.ds); r0=s.r[0]**2; T=lambda r,c,v: sp.csr_matrix((v,(r,c)),shape=(N,N)); one=np.ones(Nf); j=i+Nf
        v1=s.inc(J[2][j]+1e-30j,J[4][j]+0j).imag/1e-30; v2=s.inc(J[2][j]+0j,J[4][j]+1e-30j).imag/1e-30; bl[1][0]=bl[1][0]-T(i,j,v1)@Dxx-T(i,j,v2)@Dhh
        bl[0][0]=bl[0][0]+T(np.r_[i,i,i,o],np.r_[i+2*Nf,i+Nf,i,o],np.r_[one/r0,-(1+E)*one/r0,E*one/r0,one]); bl[1][1]=bl[1][1]+T(np.r_[i,i,o],np.r_[j,i,o],np.r_[one,-one,one])
        return sp.bmat(bl,format='csc')
    def newton(s,y,data,itmax=25,tol=1e-7,verbose=False):
        """affine-invariant damping: accept t if the simplified Newton step at the new point is shorter; converged when the full step is < tol"""
        t=1.
        for it in range(itmax):
            lu=sl.splu(s.jac(y,data)); F=s.residual(y,data); dy=lu.solve(-F); n0=np.sqrt(np.mean(dy**2)); t=min(1.,4*t)
            if np.abs(dy).max()<tol or (it>1 and np.abs(dy).max()<2e-5): y=y+dy; return y,np.abs(s.residual(y,data)).max(),it,True
            while True:
                z=y+t*dy; J=s.jets(z); ok=np.all(np.isfinite(z)) and np.abs(z[s.N:]).max()<50 and np.all((s.a+J[2][s.mid])>0)
                if ok:
                    d2=lu.solve(-s.residual(z,data)); n1=np.sqrt(np.mean(d2**2))
                    if np.isfinite(n1) and n1<=(1-t/4)*n0: break
                t/=2
                if t<2e-3: return y,n0,it,False
            y=z
            if verbose: print('  it %d step %.1e -> %.1e t %.3g'%(it,n0,n1,t),flush=True)
        return y,n0,itmax,False
    def guess(s):
        rho=np.sqrt(s.x**2+s.eta**2+2+(2.5/s.a)**2); f=-rho; f=f-f[s.outer][0]-s.R; return np.concatenate([f,0*f])
    def fields(s,y):
        J=s.jets(y); gx,gh,gxx,gxh,ghh,la=J[:6]; G=np.hypot(gx,gh); rho=np.cosh(la)*G; u=np.sinh(la)*G; P=np.exp(2*s.h/s.a)
        return dict(gx=gx,gh=gh,gxx=gxx,gxh=gxh,ghh=ghh,la=la,rho=rho,u=u,z2=gx**2+u**2,E1=(rho+gh)/P,E2=(rho-gh)*P,th=np.arctan2(-gx,u),
          e2=J)
    def solve(s,data,y=None,verbose=False,dl0=.04,ltarget=None):
        """continuation in l from 1/2 with secant predictor and step control; data[1] (outer lam) is switched on proportionally to 1-2l"""
        l=s.l
        if y is not None: y,r,it,ok=s.newton(y,data,verbose=verbose); return y,r,ok
        s.l=.5; y,r,it,ok=s.newton(s.guess(),(data[0],0*data[1]),verbose=verbose); s.path=[(.5,y)]
        if not ok: s.l=l; return y,r,False
        dl=dl0
        while s.path[-1][0]>l+1e-12:
            q=max(l,s.path[-1][0]-dl); s.l=q; p=s.path; y0=p[-1][1] if len(p)<2 else p[-1][1]+(q-p[-1][0])/(p[-1][0]-p[-2][0])*(p[-1][1]-p[-2][1])
            f=(1-2*q)/(1-2*l); y,r,it,ok=s.newton(y0,(data[0],data[1]*f),verbose=verbose)
            if verbose: print('l %.4f ok %s it %d'%(q,ok,it),flush=True)
            if ok: s.path=p[-1:]+[(q,y)]; dl=dl*1.5 if it<5 else dl
            else:
                dl/=3
                if dl<1e-4: s.lreached=p[-1][0]; s.l=l; return p[-1][1],r,False
        s.l=l; return y,r,True
if __name__=='__main__':
    import sys
    s=Wall(1.,1/3,6.,120,40); y,r,ok=s.solve((-s.R*np.ones(s.Nf),np.zeros(s.Nf)),verbose=True); f=s.fields(y)
    ax=np.where(s.axis0)[0][::8]; print('x',np.round(s.x[ax],3)); print('u',np.round(f['u'][ax],4)); print('-gx',np.round(-f['gx'][ax],4)); print('th/pi',np.round(f['th'][ax]/np.pi,4))
    m=s.mid; print('max u %.4f z2 %.4f E1 %.4f E2 %.4f min lam %.3g min(a+gxx) %.3f'%(f['u'][m].max(),f['z2'][m].max(),f['E1'][m].max(),f['E2'][m].max(),f['la'][m].min(),(s.a+f['gxx'][m]).min()))
