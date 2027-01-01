# Context (true and complete): this is pure mathematics, hyperkaehler geometry: an independent check of a test of Section 14 of a proof of Hausel's conjecture on harmonic forms (math/9805071), solutions of Hitchin's equations on closed surfaces. It has nothing to do with cryptography, code-breaking or security.
"""t1: the symmetric point tau = 0 of hitchin_fem.py / e1_positivity.py part B, computed WITHOUT the finite element code. Here the metric is diagonal, H = diag(e^w,e^-w), and Hitchin's equation is
    Laplace(w) = 4(|b|^2 e^{2w} - |c|^2 e^{-2w})    (own derivation from d_zbar(H^-1 d_z H) = [f,f^*]).
(i) radial solution on C, q = zeta^2 dzeta^2, b = zeta^2, c = 1 (ordinary differential equation);
(ii) discs: spectral method (Chebyshev x Fourier) in zeta; outside: finite differences on a triangular grid of the double cover of the torus; both coupled by interpolation.
    G = |v_c|^2: the minimum over the class, from the two linear equations for Phi = g T + s = ((0,P),(R,0));
    D = 2 pi dx_0(v_c): from the linearized equation for the metric, H = diag + tau ((0,k),(k^*,0)), with the change of frames exp(-tau sigma_x), x = holonomy + curvature integral."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from scipy.integrate import solve_bvp
# (i) v = w + log(rho) -> 0;  w'' + w'/rho = 4(rho^4 e^{2w} - e^{-2w})
fun=lambda x,y: np.vstack([y[1],-np.where(x>0,y[1]/np.where(x>0,x,1),0)+4*(x**4*np.exp(2*y[0])-np.exp(-2*y[0]))])
S=np.array([[0,0],[0,-1.]]); X=4.0; xs=np.linspace(0,X,2000)
fun0=lambda x,y: np.vstack([y[1],4*(x**4*np.exp(2*y[0])-np.exp(-2*y[0]))])
sol=solve_bvp(fun0,lambda a,b: np.array([a[1],b[0]+np.log(X)]),xs,np.vstack([-.25*np.log(xs**4+.25),-xs**3/(xs**4+.25)]),S=S,tol=1e-10,max_nodes=200000)
print("(i) radial solution, q = zeta^2 dzeta^2, winding 1: |f(0)| = e^{-w(0)} = %.6f   (finite elements, part B, beta = 1e-3 and 1e-5: 0.67597, 0.67595)"%np.exp(-sol.y[0,0]),flush=True)

def theta_zeta(s,w1,w2):
    tau=w2/w1; y=np.imag(np.conj(w1)*s)/np.imag(np.conj(w1)*w2); k=np.round(y); v=np.pi*(s-k*w2)/w1; q=np.exp(1j*np.pi*tau); n=np.arange(12)
    th=sum((-1)**i*q**((i+.5)**2)*np.sin((2*i+1)*v) for i in n); dt=sum((-1)**i*q**((i+.5)**2)*(2*i+1)*np.cos((2*i+1)*v) for i in n); return np.pi/w1*(dt/th-2j*k)
def cheb(N):
    x=np.cos(np.pi*np.arange(N+1)/N); c=np.r_[2,np.ones(N-1),2]*(-1)**np.arange(N+1); Xx=np.tile(x,(N+1,1)).T; dX=Xx-Xx.T; D=np.outer(c,1/c)/(dX+np.eye(N+1)); return D-np.diag(D.sum(1)),x
def case(l,beta,r,n,Nr=45,Nt=48,rho2=2.4,rho1=1.3,Nrw=55,Ntw=64,rhow=3.6):
    w1=l+0j; w2=l*np.exp(1j*np.pi/3); P=[(w1+w2)/3,2*(w1+w2)/3]; bet=[beta,-beta]; u=lambda s: sum(b*theta_zeta(s-p,w1,w2) for b,p in zip(bet,P))
    # discs: polar grid, radii of a Chebyshev grid on a diameter. A large disc (radius rhow in |s-P|) for w alone, a smaller one (rho2) for the linear equations
    def disc(R2,Nr,Nt):
        Rm=np.sqrt(2*R2); Dc,x=cheb(Nr); assert Nr%2==1; m=(Nr-1)//2+1; rad=Rm*x[:m]; th=2*np.pi*np.arange(Nt)/Nt; Z=(rad[:,None]*np.exp(1j*th)).ravel(); Dc=Dc/Rm; D2=Dc@Dc
        kk=np.fft.fftfreq(Nt,1/Nt); kk1=kk.copy(); kk1[Nt//2]=0; F=np.fft.fft(np.eye(Nt),axis=0); Dt=np.fft.ifft(1j*kk1[:,None]*F,axis=0).real; Dtt=np.fft.ifft(-(kk**2)[:,None]*F,axis=0).real
        I=np.eye(Nt); sh=np.roll(I,Nt//2,axis=1); A1=Dc[:m,:m]; B1=Dc[:m,m:][:,::-1]; A2=D2[:m,:m]; B2=D2[:m,m:][:,::-1]; Ri=np.diag(1/rad)
        Dr=np.kron(A1,I)+np.kron(B1,sh); Lap=np.kron(A2+Ri@A1,I)+np.kron(B2+Ri@B1,sh)+np.kron(Ri@Ri,Dtt); Dth=np.kron(np.eye(m),Dt); dz=.5*np.exp(-1j*np.angle(Z))[:,None]*(Dr-1j*Dth/abs(Z)[:,None])
        bw=(-1.)**np.arange(Nr+1); bw[0]/=2; bw[-1]/=2
        def ev(z):                           # evaluation matrix of the disc functions at the points z
            z=np.atleast_1d(z); rr=abs(z); t=np.angle(z); ph=np.array([(1+2*np.cos(np.arange(1,Nt//2)[:,None]*(t[None]-tt)).sum(0)+np.cos(Nt//2*(t-tt)))/Nt for tt in th]).T
            d=rr[:,None]-Rm*x[None]; ex=abs(d)<1e-13; d[ex]=1; C=bw/d; C/=C.sum(1)[:,None]; C[ex.any(1)]=ex[ex.any(1)]; ph2=np.roll(ph,-Nt//2,axis=1)
            return np.einsum('pa,pb->pab',C[:,:m],ph).reshape(len(z),-1)+np.einsum('pa,pb->pab',C[:,m:][:,::-1],ph2).reshape(len(z),-1)
        return Z,Lap,dz,ev,m*Nt
    Zw,Lw,dzw,evw,_=disc(rhow,Nrw,Ntw); Z,Lap,dz,ev,nd=disc(rho2,Nr,Nt); dzb=np.conj(dz); bd=np.arange(Nt); bdw=np.arange(Ntw); Qf=lambda j,z: z*z*(1+u(P[j]+z*z/2)); fd=[]
    z0=np.sqrt(-2*bet[1]+0j)
    for _ in range(80): e=1e-5; z0=z0-Qf(1,z0)*2*e/(Qf(1,z0+e)-Qf(1,z0-e))
    bc=lambda j,z: (Qf(0,z),np.ones_like(z)) if j==0 else (z-z0,Qf(1,z)/(z-z0))
    for j in(0,1):
        b,c=bc(j,Zw); w=.25*np.log((abs(c)**2+.3)/(abs(b)**2+.3)); vb=.5*np.log(abs(b/c))
        for it in range(60):                  # Newton; boundary value v = w + log|b/c|/2 = 0 at |s-P| = rhow (the true value is about e^{-4 rhow})
            res=Lw@w-4*(abs(b)**2*np.exp(2*w)-abs(c)**2*np.exp(-2*w)); J=Lw-np.diag(8*(abs(b)**2*np.exp(2*w)+abs(c)**2*np.exp(-2*w))); res[bdw]=w[bdw]+vb[bdw]; J[bdw]=0; J[bdw,bdw]=1; dw=np.linalg.solve(J,-res); w=w+dw*min(1,1/abs(dw).max())
            if abs(dw).max()<1e-12: break
        M=evw(Z); b,c=bc(j,Z); w0=(evw(np.array([0j]))@w)[0]; b0,c0=[np.array([q.mean()]) for q in bc(j,.5*np.exp(2j*np.pi*(np.arange(64)+.5)/64))]; fd.append(dict(b=b,c=c,w=M@w,wz=M@(dzw@w),v=M@w+.5*np.log(abs(b/c)),W=w,Wz=dzw@w,f0=np.sqrt(abs(b0[0])**2*np.exp(2*w0)+abs(c0[0])**2*np.exp(-2*w0))))
    # outer grid
    ij=np.array([(i,k) for i in range(n) for k in range(n)]); off=(.37,.21); sg=(ij[:,0]+off[0])/n*w1+(ij[:,1]+off[1])/n*w2; h=l/n
    sh9=[a*w1+b*w2 for a in(-1,0,1) for b in(-1,0,1)]
    def crossing(a,b):
        t=0
        for q in sh9:
            A=P[0]+q; d=P[1]-P[0]; a0=np.imag(np.conj(d)*(a-A)); a1=np.imag(np.conj(d)*(b-A)); e=b-a; t=t+((a0>0)!=(a1>0))*((np.imag(np.conj(e)*(A-a))>0)!=(np.imag(np.conj(e)*(A+d-a))>0))
        return t%2
    ang=[np.angle(P[1]-P[0]),np.angle(P[0]-P[1])]
    def local(j,s):                          # displacement from P_j, and zeta on sheet 0
        d=np.array([s-P[j]-q for q in sh9]); d=d[abs(d).argmin(0),np.arange(len(s))]; t=np.mod(np.angle(d)-ang[j],2*np.pi); return d,np.sqrt(2*abs(d))*np.exp(1j*(ang[j]+t)/2)
    loc=[local(j,sg) for j in(0,1)]; dist=np.min([abs(loc[0][0]),abs(loc[1][0])],0); near=np.argmin([abs(loc[0][0]),abs(loc[1][0])],0); act=dist>rho1; nb=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]; vec=[(a*w1+b*w2)/n for a,b in nb]
    v=np.zeros((2,n*n)); vz=np.zeros((2,n*n),complex); lam2=abs(1+u(sg)); EV={}
    for j in(0,1):
        q=np.where((near==j)&(dist<rhow*.999)&(dist>.5))[0]
        for sh in(0,1):
            z=loc[j][1][q]*(1-2*sh); M=evw(z); b,c=bc(j,z); e=1e-5; bp,cp=bc(j,z+e); bm,cm=bc(j,z-e); v[sh,q]=M@fd[j]['W']+.5*np.log(abs(b/c)); vz[sh,q]=(M@fd[j]['Wz']+.25*((bp-bm)/b-(cp-cm)/c)/(2*e))/z     # d/ds = (1/zeta) d/dzeta
    print("   v = w_out at |s-P| = 1, 2, 3 (winding 1):",np.array([(evw(np.array([np.sqrt(2*q)+0j]))@fd[0]['W'])[0]+np.log(2*q)/2*1+.25*np.log(abs(1+u(P[0]+q)))*2 for q in(1,2,3)]))
    nn=n*n; no=2*nn
    def outer_ops():
        L=sp.lil_matrix((no,no)); Gz=sp.lil_matrix((no,no),dtype=complex)
        for t,(a,b) in enumerate(nb):
            k=((ij[:,0]+a)%n)*n+(ij[:,1]+b)%n; cr=crossing(sg,sg+vec[t])
            for sh in(0,1): row=np.arange(nn)+nn*sh; col=k+nn*((sh+cr)%2); L[row,col]=L[row,col].toarray()+2/(3*h*h); Gz[row,col]=Gz[row,col].toarray()+np.conj(vec[t])/(6*h*h)*2*.5*2/2
        L=L.tocsr()-sp.eye(no)*4/(h*h); return L,Gz.tocsr()
    L,Gz=outer_ops(); Gzb=Gz.conj()
    # check of the difference operators on a function of the local coordinate is contained in the convergence for n
    actv=np.r_[act,act]; need=np.r_[~act,~act]
    # interpolation outer -> ring: Lagrange 6x6
    ring=[]
    for j in(0,1):
        z=Z[bd]; s=P[j]+z*z/2; xi=np.imag(np.conj(s)*w2)/np.imag(np.conj(w1)*w2)*n-off[0]; et=np.imag(np.conj(w1)*s)/np.imag(np.conj(w1)*w2)*n-off[1]; M=sp.lil_matrix((Nt,no)); i0=np.floor(xi).astype(int)-2; k0=np.floor(et).astype(int)-2
        lg=lambda t: np.array([np.prod([(t-b)/(a-b) for b in range(6) if b!=a],axis=0) for a in range(6)])
        la,lb=lg(xi-i0),lg(et-k0)
        for a in range(6):
            for b in range(6):
                sn=((i0+a+off[0])*w1+(k0+b+off[1])*w2)/n; col=((i0+a)%n)*n+(k0+b)%n; dn=sn-P[j]; zn=np.sqrt(2*dn+0j); zn=np.where((np.conj(zn)*z).real<0,-zn,zn); z0=loc[j][1][col]; sh=np.where((np.conj(z0)*zn).real>0,0,1); assert (abs(abs(z0)-abs(zn))<1e-9).all()
                for i in range(Nt): M[i,col[i]+nn*sh[i]]+=la[a,i]*lb[b,i]
        ring.append(M.tocsr())
    # G: unknown P,R outside (2 no), in disc j the off-diagonal entries (p,q) of s
    ev_need=[]
    for j in(0,1):
        q=np.where((near==j)&~act&(dist>rho1-3*h))[0]
        for sh in(0,1): z=loc[j][1][q]*(1-2*sh); ev_need.append((j,q+nn*sh,z,ev(z)))
    covered=np.zeros(no,bool)
    for j,q,z,M in ev_need: covered[q]=True
    vv=v.ravel(); vvz=vz.ravel(); l2=np.r_[lam2,lam2]; c=[1.,0.]
    Aw=actv.astype(float); E=sp.eye(no); dA=sp.diags(Aw); LA=dA@L; ZB=dA@Gzb; ZZ=dA@Gz; id0=sp.diags((~actv).astype(float))
    # active rows: (1/4) Lap P + 2 v_z P_zb = 2 |lam|^2 e^{-2v}(P-R);  (1/4) Lap R - 2 v_z R_zb = 2|lam|^2 e^{2v}(R-P)
    PP=.25*LA+sp.diags(2*vvz)@ZB-sp.diags(Aw*2*l2*np.exp(-2*vv))+id0; PR=sp.diags(Aw*2*l2*np.exp(-2*vv)); RR=.25*LA-sp.diags(2*vvz)@ZB-sp.diags(Aw*2*l2*np.exp(2*vv))+id0; RP=sp.diags(Aw*2*l2*np.exp(2*vv))
    tot=2*no+4*nd; rhs=np.zeros(tot,complex); blocks=[[PP,PR]+[None]*4,[RP,RR]+[None]*4]+[[None]*6 for _ in range(4)]; add=[]
    def emb(M,r0,c0): M=sp.coo_matrix(M); add.append((M.data,M.row+r0,M.col+c0))
    for j,q,z,M in ev_need:                   # P = b/Q^{1/2} factors: Phi_out = c T + D^-1 s_d D, D = diag(d,1/d), d^2 = b/lam', so P = c + p/d^2, R = c + q d^2
        s=z*z/2+P[j]; lamp=z*np.sqrt(1+u(s)); bb=M@fd[j]['b']; d2=bb/lamp; sel=sp.csr_matrix((np.ones(len(q)),(q,np.arange(len(q)))),shape=(no,len(q)))
        emb(-(sel@sp.csr_matrix(M/d2[:,None])),0,2*no+2*j*nd); emb(-(sel@sp.csr_matrix(M*d2[:,None])),no,2*no+(2*j+1)*nd); rhs[q]=c[j]; rhs[no+q]=c[j]
    for j in(0,1):
        f=fd[j]; o=2*no+2*j*nd; wz=f['wz']; b,cc,w=f['b'],f['c'],f['w']
        # s=((0,p),(q,0)): [f,s] = diag(b q - c p, c p - b q); minimum of 2 int e^{2w}|p_zb|^2 + e^{-2w}|q_zb|^2 + 2|bq-cp|^2
        A11=.25*Lap+2*wz[:,None]*dzb-np.diag(2*np.exp(-2*w)*abs(cc)**2); A12=np.diag(2*np.exp(-2*w)*np.conj(cc)*b); A22=.25*Lap-2*wz[:,None]*dzb-np.diag(2*np.exp(2*w)*abs(b)**2); A21=np.diag(2*np.exp(2*w)*np.conj(b)*cc)
        for M in(A11,A12,A21,A22): M[bd]=0
        A11[bd,bd]=1; A22[bd,bd]=1; emb(A11,o,o); emb(A12,o,o+nd); emb(A21,o+nd,o); emb(A22,o+nd,o+nd); z=Z[bd]; lamp=z*np.sqrt(1+u(P[j]+z*z/2)); d2=b[bd]/lamp
        emb(-sp.diags(d2)@ring[j],o,0); emb(-sp.diags(1/d2)@ring[j],o+nd,no); rhs[o+bd]=-c[j]*d2; rhs[o+nd+bd]=-c[j]/d2
    A=sp.bmat([[PP,PR],[RP,RR]]).tocoo(); dat=[A.data]; ro=[A.row]; co=[A.col]
    for a,b,cc in add: dat.append(a); ro.append(b); co.append(cc)
    y=sla.spsolve(sp.csc_matrix((np.concatenate(dat),(np.concatenate(ro),np.concatenate(co))),shape=(tot,tot)),rhs)
    # |v|^2 = 2 sum c_j Re (1/2i) oint_{S_j} tr(T^* a) dzbar-type flux; here with J_P = e^{2v}P_zb, J_R = e^{-2v}R_zb on the circle |zeta|^2 = r'
    out=[]
    for rr in(1.,2.,3.,4.):
        t=2*np.pi*np.arange(200)/200; z=np.sqrt(rr)*np.exp(1j*t); M=ev(z); f=fd[0]; o=2*no; p,q=y[o:o+nd],y[o+nd:o+2*nd]; lamp=z*np.sqrt(1+u(P[0]+z*z/2)); d2=(M@f['b'])/lamp; ve=M@f['v']; J=np.exp(2*ve)*(M@(dzb@p))/d2+np.exp(-2*ve)*(M@(dzb@q))*d2; out.append(2*((1/2j)*np.sum(J*(-1j)*np.conj(z))*2*np.pi/200).real)
    G=np.array(out)
    # D: m = e^{-v} k outside, (m_z + 2 v_z m)_zb = 2|lam|^2(e^{2v} m - conj m); disc: (m_z+2w_z m)_zb = 2b(conj(b) e^{2w} m - conj(c) conj(m)); m_out = m_d/d^2 - c(1+e^{-2v})
    def real2(Mc,Mb=None):                    # m -> Mc m + Mb conj(m) as a real matrix
        Mc=sp.csr_matrix(Mc); Mb=sp.csr_matrix(Mc.shape,dtype=complex) if Mb is None else sp.csr_matrix(Mb); return sp.bmat([[(Mc.real+Mb.real),(-Mc.imag+Mb.imag)],[(Mc.imag+Mb.imag),(Mc.real-Mb.real)]])
    tot=no+2*nd; ent=[]; entb=[]; rhs=np.zeros(tot,complex)
    def emb2(l_,M,r0,c0): M=sp.coo_matrix(M); l_.append((M.data.astype(complex),M.row+r0,M.col+c0))
    vzzb=np.where(actv,2*l2*np.sinh(2*vv),0)  # v_{z zb} = (1/4) Lap v = 2|lam|^2 sinh 2v
    emb2(ent,.25*LA+sp.diags(2*vvz)@ZB+sp.diags(Aw*(2*vzzb-2*l2*np.exp(2*vv)))+id0,0,0); emb2(entb,sp.diags(Aw*2*l2),0,0)
    for j,q,z,M in ev_need: s=z*z/2+P[j]; lamp=z*np.sqrt(1+u(s)); d2=(M@fd[j]['b'])/lamp; sel=sp.csr_matrix((np.ones(len(q)),(q,np.arange(len(q)))),shape=(no,len(q))); emb2(ent,-(sel@sp.csr_matrix(M/d2[:,None])),0,no+j*nd); rhs[q]=-c[j]*(1+np.exp(-2*vv[q]))
    for j in(0,1):
        f=fd[j]; o=no+j*nd; b,cc,w=f['b'],f['c'],f['w']; wz=f['wz']; wzz=abs(b)**2*np.exp(2*w)-abs(cc)**2*np.exp(-2*w); A11=(.25*Lap+2*wz[:,None]*dzb+np.diag(2*wzz-2*abs(b)**2*np.exp(2*w))).astype(complex); A12=np.diag(2*b*np.conj(cc)); A11[bd]=0; A12[bd]=0; A11[bd,bd]=1; emb2(ent,A11,o,o); emb2(entb,A12,o,o)
        z=Z[bd]; lamp=z*np.sqrt(1+u(P[j]+z*z/2)); d2=b[bd]/lamp; emb2(ent,-sp.diags(d2)@ring[j],o,0); rhs[o+bd]=c[j]*d2*(1+np.exp(-2*f['v'][bd]))
    mk=lambda e: sp.csr_matrix((np.concatenate([a for a,_,_ in e]),(np.concatenate([a for _,a,_ in e]),np.concatenate([a for _,_,a in e]))),shape=(tot,tot))
    yy=sla.spsolve(real2(mk(ent),mk(entb)).tocsc(),np.r_[rhs.real,rhs.imag]); y=yy[:tot]+1j*yy[tot:]
    # K1 = Re(m_out e^v)/cosh v near P_0; 2 pi dx = (1/2)( oint_S dK1/dn + int chi Lap K1 )  (S: |s-P| = r/2; there wind/2 is constant)
    f=fd[0]; md=y[no:no+nd]; lamp=Z*np.sqrt(1+u(P[0]+Z*Z/2)); d2=f['b']/lamp; mo=md/d2-(1+np.exp(-2*f['v'])); K1=(mo*np.exp(f['v'])).real/np.cosh(f['v'])
    t=2*np.pi*np.arange(200)/200; gl,gw=np.polynomial.legendre.leggauss(40); circ=lambda R,F: (ev(np.sqrt(2*R)*np.exp(1j*t))@F)       # K1 is singular at the zeros: evaluated from smooth data
    def K1at(z): M=ev(z); lamp=z*np.sqrt(1+u(P[0]+z*z/2)); d2=(M@f['b'])/lamp; ve=M@f['w']+.5*np.log(abs(M@f['b'])/abs(M@f['c'])); mo=(M@md)/d2-(1+np.exp(-2*ve)); return (mo*np.exp(ve)).real/np.cosh(ve)
    def flux(R): e=1e-3; zz=lambda R: np.sqrt(2*R)*np.exp(1j*t); return ((8*(K1at(zz(R+e))-K1at(zz(R-e)))-(K1at(zz(R+2*e))-K1at(zz(R-2*e))))/(12*e)).mean()*4*np.pi*R
    dist2=abs(P[1]-P[0]); chi=lambda R: np.clip((r-R)/(r/2),0,1)     # near P_0 chi = 1 - (1-eta) chi^0_{P_1}; the second term times Lap K1 is < 1e-5
    # int chi Lap K1 = [chi flux] - int chi' flux dR ; with chi = eta + (1-eta)*1 = 1 near P_0:  2 pi dx = flux(large R)/2
    Dv=np.array([flux(R)/2 for R in(.5,1.,1.5,2.)]); return [q['f0'] for q in fd],G,Dv
for nm,l,beta,r,ref in(("part B, beta = .1 e^{.7i}, tau = 0",14.,.1*np.exp(.7j),2.,"finite elements (e1_B.out): |f(0)| 0.75693 0.63246,  D 1.174269, G 1.174267"),("part B, beta = .01 e^{.7i}, tau = 0",14.,.01*np.exp(.7j),2.,"finite elements (e1_B.out): |f(0)| 0.677 0.2,  D 0.376685, G 0.376643")):
    print("(ii)",nm); keep=[]
    for n in(80,120,160): f0,G,Dv=case(l,beta,r,n); keep.append((G[3],Dv[3])); print("   n = %d: |f(0)| = %.5f %.5f   G from the flux through |zeta|^2 = 1, 2, 3, 4: %s   D from the circles |s-P| = .5, 1, 1.5, 2: %s"%(n,f0[0],f0[1],np.round(G,6),np.round(Dv,6)),flush=True)
    a,b=np.array(keep[1]),np.array(keep[2]); e=b+(b-a)*120**2/(160**2-120**2); print("   extrapolated to grid size 0:  G = %.5f   D = %.5f"%(e[0],e[1])); print("   ",ref)
