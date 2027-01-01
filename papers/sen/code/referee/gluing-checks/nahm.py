# Context (true and complete): mathematics, moduli spaces of SU(2) monopoles on R^3 (Sen's conjecture): Nahm data and the L2 metric. Nothing here concerns cryptography or security.
import numpy as np
from scipy.integrate import solve_ivp
eps=np.zeros((3,3,3))
for (i,j,k,s) in [(0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(2,1,0,-1),(1,0,2,-1)]: eps[i,j,k]=s
def com(a,b): return a@b-b@a
def spin(n):
    """antihermitian tau_i, [tau_1,tau_2]=tau_3, dimension n"""
    j=(n-1)/2; m=np.arange(j,-j-1,-1)
    Jz=np.diag(m).astype(complex); Jp=np.zeros((n,n),complex)
    for a in range(n-1): Jp[a,a+1]=np.sqrt(j*(j+1)-m[a+1]*(m[a+1]+1))
    Jx=(Jp+Jp.conj().T)/2; Jy=(Jp-Jp.conj().T)/(2*1j)
    return np.array([-1j*Jx,-1j*Jy,-1j*Jz])
def basis(n):
    B=[]
    for a in range(n):
        for b in range(a+1,n):
            M=np.zeros((n,n),complex); M[a,b]=1; M[b,a]=-1; B.append(M/np.sqrt(2))
            M=np.zeros((n,n),complex); M[a,b]=1j; M[b,a]=1j; B.append(M/np.sqrt(2))
    for d in range(1,n):
        v=np.zeros(n); v[:d]=1; v[d]=-d; B.append(np.diag(1j*v/np.linalg.norm(v)))
    return np.array(B)
class N:
    def __init__(s,n):
        s.n=n; s.tau=spin(n); s.B=basis(n); s.d=n*n-1
        s.R=-s.tau
        s.f=np.einsum('aij,bjk,cki->abc',s.B,s.B,s.B); s.f=-(s.f-np.transpose(s.f,(1,0,2))).real  # [B_a,B_b]=f_abc B_c
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            assert np.allclose(com(s.tau[i],s.tau[j]),s.tau[k])
        s.Rv=s.vec(s.R)
        # M(X)_i = eps_ijk [R_j,X_k]
        d=s.d; M=np.zeros((3*d,3*d))
        for i in range(3):
            for k in range(3):
                for j in range(3):
                    if eps[i,j,k]: M[i*d:(i+1)*d,k*d:(k+1)*d]+=eps[i,j,k]*s.ad(s.Rv[j])
        s.M=M
    def vec(s,X): return -np.einsum('...ij,aji->...a',X,s.B).real
    def mat(s,v): return np.einsum('...a,aij->...ij',v,s.B)
    def ad(s,v): return np.einsum('a,abc->cb',v,s.f)     # matrix of [v,.]
    def br(s,u,v): return np.einsum('a,b,abc->c',u,v,s.f)
    def quad(s,X,Y):
        o=np.zeros((3,s.d))
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            o[i]=0.5*(s.br(X[j],Y[k])-s.br(X[k],Y[j]))
        return o
    def series(s,Q,O,order=30):
        """T = R/t + sum_{n>=1} c_n t^n ; Q sym traceless 3x3, O sym traceless rank 3"""
        c={0:np.zeros((3,s.d))}
        c1=np.einsum('ij,jab->iab',Q,s.tau); tt=np.einsum('jab,kbc->jkac',s.tau,s.tau); tt=1j*(tt+np.transpose(tt,(1,0,2,3)))
        c2=np.einsum('ijk,jkab->iab',O,tt)
        for n in range(1,order+1):
            rhs=np.zeros((3,s.d))
            for a in range(0,n):
                b=n-1-a
                if a in c and b in c: rhs=rhs+s.quad(c[a],c[b])
            A=n*np.eye(3*s.d)-s.M
            x=np.linalg.lstsq(A,rhs.ravel(),rcond=1e-10)[0]
            assert np.abs(A@x-rhs.ravel()).max()<1e-8*(1+np.abs(rhs).max()),n
            c[n]=x.reshape(3,s.d)
            if n==1: c[n]=c[n]+s.vec(c1)
            if n==2: c[n]=c[n]+s.vec(c2)
        return np.array([c[n] for n in range(order+1)])
    def rhs(s,t,y):
        T=y.reshape(3,s.d); return np.concatenate([s.br(T[(i+1)%3],T[(i+2)%3]) for i in range(3)])
    def evals(s,c,t):
        p=t**np.arange(len(c)); return s.Rv/t+np.einsum('n,nia->ia',p,c)
    def start(s,c):
        g=max((np.abs(c[n]).max()+1e-300)**(1/n) for n in range(10,len(c)))
        return min(0.35/g,0.3)
    def flow(s,Q,O,t1=1.0,dense=False):
        c=s.series(Q,O); t0=s.start(c)
        r=solve_ivp(s.rhs,(t0,t1),s.evals(c,t0).ravel(),method='DOP853',rtol=1e-12,atol=1e-13,dense_output=dense)
        return c,t0,r
    def rotnorm(s,Q,O,e,G):
        """|X_e|^2 of the rotation about e; G = unitary with G T_i(1) G^-1 symmetric. Conjugated at the end only."""
        c,t0,r=s.flow(Q,O,1.0)
        d=s.d
        # series for eta: eta'' = -sum [T_i,[T_i,eta]] + sum [T_i,(e x T)_i];  (e x T)_i = eps_iaj e_a T_j
        cr=np.einsum('iaj,a->ij',eps,e)
        Tc=[s.Rv]+[c[n] for n in range(len(c))]   # Tc[m] coefficient of t^(m-1)
        NT=len(c)
        # operator coefficients: P_m t^(m-2), P_m=-sum_{a+b=m} ad(T_a)ad(T_b);  S_m t^(m-2)
        adT=[[s.ad(Tc[m][i]) for i in range(3)] for m in range(NT)]
        P=[];S=[]
        for m in range(NT):
            p=np.zeros((d,d)); q=np.zeros(d)
            for a in range(m+1):
                for i in range(3):
                    p-=adT[a][i]@adT[m-a][i]
                    q+=adT[a][i]@(cr[i]@Tc[m-a])
            P.append(p);S.append(q)
        def ser(kind,free=None):
            x=[]
            for n in range(NT):
                rh=(S[n].copy() if kind=='p' else np.zeros(d))
                for m in range(1,n+1): rh+=P[m]@x[n-m]
                A=n*(n-1)*np.eye(d)-P[0]
                if n==0 and kind=='p':
                    x.append(s.vec(np.einsum('a,aij->ij',e,s.tau))); 
                    assert np.abs(A@x[0]-rh).max()<1e-9; continue
                y=np.linalg.lstsq(A,rh,rcond=1e-10)[0]
                assert np.abs(A@y-rh).max()<1e-7*(1+np.abs(rh).max()),(n,kind)
                if free is not None and free[0]==n: y=y+free[1]
                x.append(y)
            return np.array(x)
        sols=[ser('p')]
        w,V=np.linalg.eigh(P[0])
        for lam,n in ((2,2),(6,3),(12,4)):
            for a in range(d):
                if abs(w[a]-lam)<1e-8: sols.append(ser('h',(n,V[:,a])))
        m=len(sols)
        assert m==d+1,(m,d,w)
        pw=t0**np.arange(NT); dpw=np.arange(NT)*t0**(np.arange(NT)-1.0)
        E0=np.array([pw@x for x in sols]); D0=np.array([dpw@x for x in sols])
        def full(t,y):
            T=y[:3*d].reshape(3,d); H=y[3*d:3*d+m*d].reshape(m,d); K=y[3*d+m*d:3*d+2*m*d].reshape(m,d)
            A=[s.ad(T[i]) for i in range(3)]
            p=-sum(a@a for a in A); q=sum(A[i]@(cr[i]@T) for i in range(3))
            dK=H@p.T; dK[0]+=q
            # quadratic form: t_i^(alpha) = -A_i H_alpha (+ (e x T)_i for alpha=0), t_0=-K
            ti=np.array([-(H@A[i].T) for i in range(3)])
            for i in range(3): ti[i][0]+=cr[i]@T
            g=np.einsum('iab,icb->ac',ti,ti)+K@K.T
            dT=np.concatenate([s.br(T[(i+1)%3],T[(i+2)%3]) for i in range(3)])
            return np.concatenate([dT,K.ravel(),dK.ravel(),g.ravel()])
        # quadrature of the series part on (0,t0): Gauss
        xg,wg=np.polynomial.legendre.leggauss(16); I0=np.zeros((m,m))
        for x,wt in zip((xg+1)/2*t0,wg/2*t0):
            pp=x**np.arange(NT); dp=np.arange(NT)*x**(np.arange(NT)-1.0)
            H=np.array([pp@z for z in sols]);K=np.array([dp@z for z in sols]);T=s.evals(c,x)
            A=[s.ad(T[i]) for i in range(3)]
            ti=np.array([-(H@A[i].T) for i in range(3)])
            for i in range(3): ti[i][0]+=cr[i]@T
            I0+=wt*(np.einsum('iab,icb->ac',ti,ti)+K@K.T)
        y0=np.concatenate([s.evals(c,t0).ravel(),E0.ravel(),D0.ravel(),I0.ravel()])
        r=solve_ivp(full,(t0,1.0),y0,method='DOP853',rtol=1e-11,atol=1e-13)
        y=r.y[:,-1]; H=y[3*d:3*d+m*d].reshape(m,d); K=y[3*d+m*d:3*d+2*m*d].reshape(m,d); g=y[3*d+2*m*d:].reshape(m,m)
        # boundary condition in the symmetric gauge: eta antisymmetric part free => sym part of eta(1)=0, antisym part of eta'(1)=0
        Hm=np.array([G@s.mat(h)@G.conj().T for h in H]); Km=np.array([G@s.mat(h)@G.conj().T for h in K])
        eqs=[]
        for a in range(m):
            eqs.append(np.concatenate([s.vec((Hm[a]+Hm[a].T)/2),s.vec((Km[a]-Km[a].T)/2)]))
        eqs=np.array(eqs).T
        x=np.linalg.lstsq(eqs[:,1:],-eqs[:,0],rcond=None)[0]
        res=np.abs(eqs[:,1:]@x+eqs[:,0]).max()
        z=np.concatenate([[1.],x])
        return 2*z@g@z,res
def symgauge(T):
    """unitary G with G T_i G^-1 symmetric for a triple with T_i^T = u T_i u^-1"""
    n=T.shape[1]
    A=np.concatenate([np.kron(np.eye(n),T[i].T)-np.kron(T[i].T,np.eye(n)) for i in range(3)])
    U,S,V=np.linalg.svd(A); u=V[-1].conj().reshape(n,n); u=u/np.sqrt(np.abs(np.trace(u@u.conj().T))/n)
    # u symmetric unitary; find G with G^T G = u
    u=(u+u.T)/2 if np.linalg.norm(u-u.T)<np.linalg.norm(u+u.T) else u
    # Takagi: u = G^T G ; simultaneous diagonalisation of Re u, Im u
    Re,Im=u.real,u.imag; w,O=np.linalg.eigh(Re+0.7312*Im); D=O.T@u@O
    G=np.diag(np.sqrt(np.diag(D)))@O.T
    return G,S[-1],np.abs(G@G.conj().T-np.eye(n)).max()
