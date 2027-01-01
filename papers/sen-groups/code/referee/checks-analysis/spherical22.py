# Context (true and complete): pure mathematics, hyperkaehler geometry: moduli spaces of magnetic monopoles on R^3 and their
# square-integrable harmonic forms (generalisations of Sen's conjecture, hep-th/9402032).  Nothing here concerns cryptography,
# code-breaking or security.
#
# Lemmas 3.1, 3.2, 3.10 and 3.16 on the spherically symmetric SU(3) monopole of charge m=(2,2) (principal SU(2)), ANY mass vector mu.
#   Phi = Ad_g phi(r), phi = phi_1 a1^ + phi_2 a2^ ;  phi_i' = (1-A_i^2)/r^2 ,  A_i' = - a_i(phi) A_i ,  |B|^2 = 2(A_1^2+A_2^2)/r^2 .
#   Exact (Toda): phi_i = Q_i'/(2Q_i) - 1/r, A_i^2/r^2 = -(ln Q_i)''/2, Q_1 = sum_k e^{x_k r}/prod_{l!=k}(x_k-x_l), x = 2*(eigenvalues of mu), Q_2: x -> -x.
#   Lambda_xi = lam(r): lam_i''+2 lam_i'/r = 2 A_i^2 a_i(lam)/r^2, lam(0)=0, lam(oo)=xi ;  <K_xi,K_eta> = 4 pi lim r^2 (xi, lam_eta').
# F_{mu->mu'} commutes with T and SU(2), so it maps this monopole of mass mu to that of mass mu' (mod T) and K_xi to K_xi.  Therefore
#   (a) b = n' - n - (0,Psi_zeta) has norm <= C|zeta| in X;  (b) the Gram matrix of the K_xi changes by a factor 1+O(|zeta|).
# (a) is tested in the radial gauge, for which the difference satisfies the gauge condition by symmetry.
import numpy as np
from math import factorial
from scipy.integrate import solve_ivp
Ca=np.array([[2.,-1.],[-1.,2.]])           # a_i(phi)=Ca phi ; (a_i^,a_j^)=Ca
RM=40.
def Q012(x,r):                              # Q,Q',Q'' (up to a common positive factor)
    x=np.array(x)
    if r*np.ptp(x)<4:                       # series sum_n r^{n+2} h_n(x)/(n+2)!
        h=np.zeros(70); h[0]=1
        for xi in x:
            for n in range(1,70): h[n]+=xi*h[n-1]
        n=np.arange(70); f=np.array([1./factorial(k+2) for k in n]); w=h*f
        return (w*r**(n+2.)).sum(),(w*(n+2)*r**(n+1.)).sum(),(w*(n+2)*(n+1)*r**(n+0.)).sum()
    c=np.array([1/np.prod([x[k]-x[l] for l in range(3) if l!=k]) for k in range(3)]); e=c*np.exp((x-x.max())*r); return e.sum(),(e*x).sum(),(e*x*x).sum()
def bg(mu,r):
    x=2*np.array([mu[0],mu[1]-mu[0],-mu[1]]); ph=[];A2=[]
    for y in (x,-x):
        q,q1,q2=Q012(y,r); ph.append(q1/q/2-1/r); A2.append(r*r*(q1*q1-q*q2)/(2*q*q))
    return np.array(ph),np.array(A2)
rr=np.geomspace(1e-2,RM,8001)
def solve(x,y):
    mu=np.linalg.solve(Ca,[x,y]); P=np.array([np.r_[bg(mu,r)] .ravel() for r in rr]); ph,A2=P[:,:2].T,P[:,2:].T; r0=rr[0]
    def f(r,z):
        A=bg(mu,r)[1]; out=[]
        for j in range(2): l,q=z[4*j:4*j+2],z[4*j+2:4*j+4]; out+=[*(q/r**2),*(2*A*(Ca@l))]
        return np.array(out)
    z0=np.r_[[r0,r0,r0**2,r0**2],[r0**2,-r0**2,2*r0**3,-2*r0**3]]
    z=solve_ivp(f,(r0,RM),z0,method='DOP853',rtol=1e-10,atol=1e-13).y[:,-1]
    q=np.array([z[2:4],z[6:8]]).T; L=np.array([z[0:2],z[4:6]]).T+q/RM; Q=q@np.linalg.inv(L)
    return ph,np.sqrt(np.maximum(A2,0)),4*np.pi*Ca@Q,mu
eta=lambda t:(lambda u:u*u*u*(10-15*u+6*u*u))(np.clip((t-.25)/.25,0,1))
I=lambda g:np.trapezoid(4*np.pi*rr**2*g,rr)
X=lambda f2:I(f2)**.5+I(f2**3)**(1/6)
if __name__=='__main__':
    ph,A,G,mu=solve(1.,1.0000001); ex=1/np.tanh(rr)-1/rr; print('equal masses: |phi-(coth r-1/r)| max %.1e'%np.abs(ph-ex).max())
    for x,y in ((1.,.9),(1.,.5),(1.,.2),(1.,.1)):
        a0=min(x,y); ph,A,G,mu=solve(x,y); al=Ca@ph; h=mu[:,None]-ph
        M=[I(2*A[i]**2*al[i]/rr**2)/(2*np.pi) for i in range(2)]
        en=I(sum(2*A[i]**2*al[i]**2/rr**2 for i in range(2))+np.einsum('in,ij,jn->n',(1-A**2)/rr**2,Ca,(1-A**2)/rr**2))+8*np.pi/RM   # tail r>RM: 4 pi (m/2,m/2)/RM
        print('\nmu: a1=%.2f a2=%.2f ; a_i(phi)>0: %s ; density of M_i >=0 ; M_i(R^3)/(2pi) = %.5f %.5f (m=2,2) ; energy/(2pi(mu,m)) = %.5f'%(x,y,(al>0).all(),*M,en/(2*np.pi*mu@Ca@np.array([2,2]))))
        print('   0<=h_i<=omega_i(mu): %s ;  <K_xi,P>-2pi(xi,m): %s ; Gram of K_xi: asymmetry %.0e, eigenvalues'%((h>0).all() and (h<=mu[:,None]).all(),G@mu-2*np.pi*Ca@np.array([2.,2.]),abs(G-G.T).max()),np.linalg.eigvalsh((G+G.T)/2))
        rad=rr[np.nonzero(al.min(0)<.75*a0)[0].max()]; print('   radius outside which all a_i(phi)>=3a_0/4: %.2f, times a_0: %.2f'%(rad,rad*a0))
        cut=eta(al[0]/a0)*eta(al[1]/a0)
        for dirn in ((1.,-1.),(1.,1.),(0.,-1.)):
            s='   zeta ~ (a1,a2)=(%2.0f,%2.0f): '%dirn
            for e in (.1,.01,.001):
                p2,A2,G2,mu2=solve(x+e*a0*dirn[0],y+e*a0*dirn[1]); z=mu2-mu; nz=np.sqrt(z@Ca@z)
                d=p2-ph-np.outer(z,cut); f=np.einsum('in,ij,jn->n',d,Ca,d)+2*((A2-A)**2).sum(0)/rr**2
                Lc=np.linalg.cholesky((G+G.T)/2); ev=np.linalg.eigvalsh(np.linalg.solve(Lc,np.linalg.solve(Lc,(G2+G2.T)/2).T))
                s+=' |z|=%.4f: |b|_X/|z|=%.3f, iso %.4f ;'%(nz,X(f)/nz,np.abs(np.sqrt(ev)-1).max()/nz)
            print(s,flush=True)
