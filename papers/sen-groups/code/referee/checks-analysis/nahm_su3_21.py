# Context (true and complete): pure mathematics, hyperkaehler geometry: moduli spaces of magnetic monopoles on R^3 and their
# square-integrable harmonic forms (generalisations of Sen's conjecture, hep-th/9402032).  Nothing here concerns cryptography,
# code-breaking or security.
#
# G=SU(3), charge m = 2 a1^ + a2^ , masses a=a1(mi), b=a2(mi).  Exact L2 metric from Nahm data:
#   X_i(s) Hermitian 2x2 on (0,a], X_1'=i[X_2,X_3], pole with irreducible residue at s=0, regular at s=a;  on [a,a+b] constants x_i;
#   junction x_i = <e|X_i(a)|e>.   X_i = c_i + (1/2) sum_j R_ij f_j(s) sigma_j, f = D(cs,ds,ns)(Ds|k).
#   metric of M_m = 2 pi * L2 metric of the Nahm data (normalised by the translations: 2 pi (mi,m) |u|^2 = 2 pi (2a+b)|u|^2).
# Cluster chart of Theorem 4.1 for pi=(2a1^, a2^): pair = SU(2) monopole of charge 2 (Atiyah-Hitchin) of mass a, and one a2-monopole.
# The pair is at O(1) inner size, d=|p_1-p_2| grows.  Compared are
#  (A) the inverse metric on the 10 functions (p_1,p_2,S/|S|) (p_1,p_2 = the dipoles, S = traceless quadrupole tr X_iX_j of the pair)
#      with that of the product;  these are all directions transverse to the phases;
#  (B) the 5x5 Gram matrix of the fields K_xi (a1(xi),a2(xi)) and of the SU(2) rotations with the product metric INCLUDING the twist
#      by the bundles Q_i=O(m_j): vertical part of the rotation = K_u, a1(u_1)=-(w.n)/2, a2(u_2)=+(w.n), n=(p_1-p_2)/d.
#      The entry <X_w,K_xi> = 2 pi (w.n)(-a1(xi)/a + a2(xi)/b) is of order 1 and sees the degrees.
import numpy as np, sys
from scipy.integrate import solve_ivp
from scipy.special import ellipj, ellipk
from scipy.linalg import eigh, null_space
np.set_printoptions(precision=6,suppress=True,linewidth=170)
sig=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex); I2=np.eye(2,dtype=complex)
eps=np.zeros((3,3,3))
for i,j,k in ((0,1,2),(1,2,0),(2,0,1)): eps[i,j,k]=1; eps[i,k,j]=-1
# y=(y_0..y_3), y_m = i sum_A y_{mA} tau_A, tau=(1,sigma)/sqrt2, real coordinates y_{mA};  background T_i=i X_i.
# y_0' = -[T_i,y_i],   y_i' = -[y_0,T_i] + eps_ijk [T_j,y_k]      (first row: gauge condition)
# [i t_b, i sigma_c/2 ..]: [i sigma_b/s2, i f sigma_j/2] = - (f/2 s2) 2i eps_bjc sigma_c = - f eps_bjc (i sigma_c/s2)
def Lmat(T):                      # T[i,b]: T_i = i sum_b T_ib sigma_b/2 ;  returns 12x12 matrix on su(2) parts y_{mb}; the u(1) parts are constant
    M=np.zeros((4,3,4,3))
    # [T_i,y] for y=i y_c sigma_c/s2:  [i T_b sigma_b/2, i y_c sigma_c/s2] = -(T_b y_c/(2 s2)) 2i eps_bcd sigma_d = -T_b y_c eps_bcd (i sigma_d/s2)
    adT=-np.einsum('ib,bcd->idc',T,eps)            # (ad T_i)_{dc}
    for i in range(3):
        M[0,:,i+1,:]-=adT[i]; M[i+1,:,0,:]+=adT[i]
        for j in range(3):
            for k in range(3): M[i+1,:,k+1,:]+=eps[i,j,k]*adT[j]
    return M.reshape(12,12)
def series_start(Tfun,sgnres,s0):  # 8 regular solutions ~ s^1 at the pole; Tfun(s) ~ Res/s
    M=Lmat(sgnres); w,V=np.linalg.eig(M); w=w.real; r=np.abs(w-1)<1e-8; assert r.sum()==8,w
    Y=null_space(M-np.eye(12),rcond=1e-8); assert Y.shape[1]==8
    return Y*s0
def integrate(Tfun,Y0,s0,s1,extra):# extra(s,Y)-> functionals to be integrated: returns Y(s1), Gram, integral of functionals
    n=Y0.shape[1]
    def f(s,z):
        Y=z[:12*n].reshape(12,n); T=Tfun(s); return np.concatenate([(Lmat(T)@Y).ravel(),(Y.T@Y).ravel(),(extra(s,T)@Y).ravel()])
    z0=np.concatenate([Y0.ravel(),(Y0.T@Y0*s0/3).ravel(),(extra(s0,Tfun(s0))@Y0*s0/1).ravel()])
    so=solve_ivp(f,(s0,s1),z0,method='DOP853',rtol=1e-12,atol=1e-14); assert so.success
    z=so.y[:,-1]; return z[:12*n].reshape(12,n),z[12*n:12*n+n*n].reshape(n,n),z[12*n+n*n:].reshape(-1,n)
def fs(D,k,s):
    sn,cn,dn,_=ellipj(D*s,k*k); return D*np.array([cn/sn,dn/sn,1/sn])
def rotfun(s,T):                   # <y,X_w> = - int tr((w x T)_i y_i) = int sum (w x T)_{ib} y_ib * (1/ s2 ...)
    # T_i=i T_ib sigma_b/2 , y_i = i y_ib sigma_b/s2 : -tr(T_i y_i)= T_ib y_ib /(2 s2) * 2 = T_ib y_ib/s2
    F=np.zeros((3,4,3))
    for w in range(3): F[w,1:,:]=np.einsum('ij,jb->ib',eps[:,w,:],T)/np.sqrt(2)     # (e_w x T)_i = eps_iwj T_j
    return F.reshape(3,12)
def quad(T,Y):                     # traceless quadrupole S_ij = tr(Xh_i Xh_j) = T_ib T_jb/2 and its derivative; dX_i=y_ib sigma_b/s2 -> dT_ib = s2 y_ib
    S=T@T.T/2; dT=np.sqrt(2)*Y.reshape(4,3,-1)[1:]
    dS=(np.einsum('ibn,jb->ijn',dT,T)+np.einsum('ib,jbn->ijn',T,dT))/2
    t=np.trace(S)/3; dt=np.einsum('iin->n',dS)/3; return S-t*np.eye(3),dS-np.einsum('ij,n->ijn',np.eye(3),dt)
def normS(S,dS):
    N=np.sqrt((S*S).sum()); dN=np.einsum('ij,ijn->n',S,dS)/N; return S/N,(dS/N-np.einsum('ij,n->ijn',S,dN)/N**2).reshape(9,-1)
def pair(a,k,R):                   # SU(2), charge 2: poles at both ends; returns inverse metric of S/|S| and rotation Gram
    K=ellipk(k*k); D=2*K/a; TL=lambda s:R*fs(D,k,s); h=a/2; s0=1e-4*a
    YL,GL,EL=integrate(TL,series_start(TL,R,s0),s0,h,rotfun)
    # from the right: s=a-t, T(a-t)=R diag(-f1,f2,f3)(t); y'=L y  ->  dy/dt=-L(T(a-t))y = L(-T(a-t)) y : background R diag(f1,-f2,-f3)
    J=np.array([1,-1,-1.]); TR=lambda t:R*(fs(D,k,t)*J); 
    YR,GR,ER=integrate(TR,series_start(TR,R*J,s0),s0,h,lambda t,T:-rotfun(t,T))
    Nl=null_space(np.hstack([YL,-YR]),rcond=1e-7); assert Nl.shape[1]==4,Nl.shape      # 4 centred directions
    A,B=Nl[:8],Nl[8:]; G=A.T@GL@A+B.T@GR@B; E=EL@A+ER@B; Y=YL@A
    S,dS=normS(*quad(TL(h),Y)); Gi=np.linalg.inv(G)
    # rotation: X_w in the tangent space; <X_w,X_w'> = E G^-1 E^T
    return S,dS@Gi@dS.T,E@Gi@E.T
def full(a,b,k,D,R,n):             # the space M(2,1); n = Bloch vector of e
    TL=lambda s:R*fs(D,k,s); s0=1e-4*a
    Y,G,E=integrate(TL,series_start(TL,R,s0),s0,a,rotfun)
    # basis: 8 su(2) solutions and 4 constants (u(1) parts, y_m = i/s2)
    N=12; Gam=np.zeros((N,N)); Gam[:8,:8]=G; Gam[8:,8:]=np.eye(4)*a
    # end values: <e|y_m|e>= i( y_mb n_b + y_m0)/s2 ;  e-perp: i(-y_mb n_b + y_m0)/s2
    YY=Y.reshape(4,3,8); ye=np.zeros((4,N)); yp=np.zeros((4,N))
    ye[:,:8]=np.einsum('mbn,b->mn',YY,n)/np.sqrt(2); yp[:,:8]=-ye[:,:8]; ye[:,8:]=np.eye(4)/np.sqrt(2); yp[:,8:]=np.eye(4)/np.sqrt(2)
    dx=ye[1:]                      # dx_i = <e|dX_i|e>, y_i = i dX_i
    ke=-ye[0]; kp=-yp[0]           # <y,K_e> = i<e|y_0(a)|e>
    Gi=np.linalg.inv(Gam); g_ee=ke@Gi@ke
    met=Gam-np.outer(ke,ke)/(g_ee+1/b)+b*dx.T@dx
    T=TL(a); xrel=T@n/2            # x - c
    dp1=np.zeros((3,N)); dp1[:,9:12]=np.eye(3)/np.sqrt(2)      # c_i: dX_i=1/s2 * identity
    S,dS=normS(*quad(TL(a/2),integrate(TL,series_start(TL,R,s0),s0,a/2,rotfun)[0])); dS=np.hstack([dS,np.zeros((9,4))])
    J=np.vstack([dp1,dx,dS]); mi=np.linalg.inv(met); H=J@mi@J.T
    # Killing fields: rotation about 0 with c = centre position c0 chosen so that 2a c + b x = 0
    c=-b*xrel/(2*a+b); x=c+xrel
    rot=np.zeros((3,N)); rot[:,:8]=E
    for w in range(3): rot[w,9:12]=np.sqrt(2)*a*np.cross(np.eye(3)[w],c)     # -int tr(i(wxc)_i 1 * i/s2) = s2 a (w x c)_i
    vr=Gi@rot.T                    # vectors
    drot=np.linalg.norm(dx@vr-np.array([np.cross(np.eye(3)[w],x) for w in range(3)]).T)
    # T: xi(0)=0, xi(a)=diag(u,xi2) on (e,eperp), xi(a+b)=xi3 ; a1=xi2, a2=xi3-xi2 (up to common sign); u eliminated
    # as vector in N x (R^3 x S^1): N-part = u K_e + xi2 K_p, S^1 part (xi3-u)/b (norm^2 b*..)
    vke,vkp=Gi@ke,Gi@kp
    # inner products in the quotient: project out  Z=(K_e, sigma=1) [S^1-part of xi: value v contributes v^2/b ]
    def ip(v1,s1,v2,s2): 
        z=g_ee+1/b; q1=ke@v1+s1*(-1)/b; q2=ke@v2+s2*(-1)/b; return v1@Gam@v2+s1*s2/b-q1*q2/z
    # S^1 part of a field: value (right end) - (left end); rotation has 0; field xi with u=0: N-part xi2 K_p, S^1-part xi3;  Z: N-part K_e, S^1-part -1
    F=[(vr[:,w],0.) for w in range(3)]+[(vkp,1.),(0*vkp,1.)]    # (a1,a2)=(1,0): xi2=1,xi3=1 ; (0,1): xi2=0, xi3=1
    P=np.array([[ip(v,s,v2,s2) for v2,s2 in F] for v,s in F])
    for i in range(3):
        for j in range(3): P[i,j]+=b*np.cross(np.eye(3)[i],x)@np.cross(np.eye(3)[j],x)
    return c,x,S,H,P,drot
def compare(a,b,k,R,n,ds,verbose=True):
    S0,HS,rotS=pair(a,k,R); K=ellipk(k*k)
    print('pair of mass a=%.3f, k=%.3f, separation of the pair about %.2f; b=%.3f'%(a,k,2*K/a,b))
    print('   <X,X> of the pair (AH), eigenvalues',np.linalg.eigvalsh(rotS))
    for d in ds:
        # D such that |x-c|=d
        lo,hi=1e-3,2*K/a*(1-1e-12); g=lambda D:np.linalg.norm(R*fs(D,k,a)@n)/2-d
        for _ in range(200):
            m=(lo+hi)/2
            if g(m)<0: lo=m
            else: hi=m
        D=(lo+hi)/2; aeff=2*K/D
        c,x,S,H,P,drot=full(a,b,k,D,R,n); p1,p2=c,x; dd=np.linalg.norm(p1-p2); nn=(p1-p2)/dd
        H0=np.zeros((15,15)); H0[:3,:3]=np.eye(3)/(2*a); H0[3:6,3:6]=np.eye(3)/b; H0[6:,6:]=HS
        ev,U=np.linalg.eigh(H0); keep=ev>1e-7*ev[-1]; W=U[:,keep]/np.sqrt(ev[keep]); lam=np.linalg.eigvalsh(W.T@H@W); leak=np.abs(U[:,~keep].T@H@U[:,~keep]).max()
        # product Gram for (X_1,X_2,X_3,K_(1,0),K_(0,1)) in units 2 pi
        best=None
        for sg in (1,-1):
            Q=np.zeros((5,5)); q=2*a*(p1@p1*np.eye(3)-np.outer(p1,p1))+b*(p2@p2*np.eye(3)-np.outer(p2,p2))+rotS
            u1=-sg*nn/2; u2=sg*nn                      # a1(u_1), a2(u_2)
            Q[:3,:3]=q+np.outer(u1,u1)*2/a+np.outer(u2,u2)/b
            Q[:3,3]=u1*2/a; Q[:3,4]=u2/b; Q[3,:3]=Q[:3,3]; Q[4,:3]=Q[:3,4]; Q[3,3]=2/a; Q[4,4]=1/b
            Lc=np.linalg.cholesky(Q); r=np.linalg.eigvalsh(np.linalg.solve(Lc,np.linalg.solve(Lc,P).T)); 
            if best is None or np.abs(r-1).max()<np.abs(best[0]-1).max(): best=(r,sg)
            other=np.abs(r-1).max() if best is None or best[1]!=sg else None
        Q0=Q.copy(); Q0[:3,:3]=q; Q0[:3,3:]=0; Q0[3:,:3]=0; Lc=np.linalg.cholesky(Q0); r0=np.linalg.eigvalsh(np.linalg.solve(Lc,np.linalg.solve(Lc,P).T))
        print(' d=%8.3f  a_eff-a=%.6f (rule 1/(2d)=%.6f, diff*d^2=%.4f)  |S-S0|=%.0e leak %.0e rot %.0e'%(dd,aeff-a,1/(2*dd),(aeff-a-1/(2*dd))*dd**2,np.abs(S-S0).max(),leak,drot))
        print('    (A) kept %d  ratios'%keep.sum(),lam,'  d*max|ratio-1| = %.4f'%(dd*np.abs(lam-1).max()))
        print('    (B) ratios',best[0],'  d*max|ratio-1| = %.4f   (without the twist max|ratio-1| = %.3f)'%(dd*np.abs(best[0]-1).max(),np.abs(r0-1).max()))
        if verbose: print('        <X.n,K> n-components: full',nn@P[:3,3],nn@P[:3,4],' product',best[1]*-1/a,best[1]*1/b,flush=True)
if __name__=='__main__':
    rng=np.random.default_rng(2)
    q,_=np.linalg.qr(rng.normal(size=(3,3))); R=q*np.sign(np.linalg.det(q))
    n=np.array([.3,.5,1.]); n/=np.linalg.norm(n)
    compare(1.0,1.0,0.6,R,n,(5,10,20,40,80,160))
    compare(1.0,0.4,0.99,R,n,(10,20,40,80,160))
    compare(0.7,1.3,0.9999,R,-n[[2,0,1]],(20,40,80,160))
