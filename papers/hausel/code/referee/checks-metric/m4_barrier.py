# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). It has nothing to do with cryptography,
# code-breaking or security.
# Referee's test of 4.1, 4.2 of genus2-metric.md near the line D_i (u = 0), |a| >= A_0, in the exact model metric on M
# V = Im tau(M)+P(X_1)e_11 (three base directions Z_1,Z_2,Z_3), 6-point normalisation (I_2, centres x_1 = +-0.2).
# Gamma_1: real periods of q = p dx^2/prod(x-w_j) (Gauss quadrature). Gamma_0: closed elliptic formulas in the local
# parameters a = B/mu, u = C/mu^2, mu^3 = G_0^2/A; relative error O(eps^2) (see m2_periods.out).
# Delta = V^{ij}(4 d_{Z_i} dbar_{Z_j} + d_{x_i}d_{x_j}) on torus invariant functions.
import numpy as np
src=open('m6_a_derivative.py').read(); exec(src[:src.index('def at(')])
w=np.array([0,1.,1.7,2.9,3.6,5.1]); gx,gw=np.polynomial.legendre.leggauss(60)
def rows1(A,B,C):
    s=np.sqrt(B*B-4*C+0j); s1,s2=(-B+s)/2,(-B-s)/2; out=[]
    for j in range(1,5):
        d=w[j+1]-w[j]; th=np.pi/4*(gx+1); W=gw*np.pi/4; x=w[j]+d*np.sin(th)**2; sr=d*np.sin(th)*np.cos(th)
        P=np.sqrt(A)*x*np.sqrt(1-s1/x)*np.sqrt(1-s2/x); R=1j*sr*np.ones_like(x,dtype=complex)
        for k in range(6):
            if k in (j,j+1): continue
            R=R*np.sqrt((x-w[k])+0j)
        out.append([np.sum(W*2*sr*x**k/(P*R)) for k in (2,1,0)])
    return np.array(out)
G02=np.prod(-w[1:]+0j)            # rest(0)^2
def geom(Lam,a,Z1):
    u=Z1*np.sqrt(-a+0j)/np.pi
    for _ in range(40):
        zu,za,z,tau=local(a,u); d=(Z1-z)/zu; u+=d
        if abs(d)<1e-11*abs(u): break
    A=np.exp(2*Lam); mu=(G02/A+0j)**(1/3.); B,C=a*mu,u*mu**2; r=rows1(A,B,C)
    da=np.array([-2*a/(3*A),1/(A*mu),0]); du=np.array([-u/(3*A),0,1/(A*mu**2)])
    a1,b1,a2,b2=r[0],r[1],r[2]+r[0],r[3]; P=np.array([za*da+zu*du,a1,a2]); D=np.diag([1,1/A**.5,1/A**.5*1.])
    Pi=np.linalg.inv(P/np.array([1,1,1])[:,None]); T=np.array([b1,b2])@Pi
    V=np.zeros((3,3)); V[0,0]=abs(tau.imag); S=T[:,1:].imag; sg=np.sign(np.trace(S)); V[1:,1:]=sg*(S+S.T)/2; V[0,1:]=V[1:,0]=sg*T[:,0].imag
    asym=abs(S-S.T).max(); Z2=Pi@np.eye(3)  # d(A,B1,C1)/dZ
    return u,da@Pi,du@Pi,V,asym,abs(z-Z1)/abs(Z1)
def run(Lam,A1,n,A0=4.,seed=3):
    rng=np.random.default_rng(seed); R=dict(B=9e9,ratio=9e9,tail=9e9,off=0.,p1=9e9,V=9e9,asym=0.,inv=0.,ga=0.,cross=0.); eps=np.exp(-Lam/3)
    for k in range(n):
        ab=A0*(3*A1/A0)**rng.random(); a=ab*np.exp(1j*rng.uniform(-1.2,1.2)); near=rng.random()<.6
        rr=10**rng.uniform(-2.5,0)/Lam if near else 10**rng.uniform(-np.log10(Lam),np.log10(.08*ab**1.5))
        ct=rng.uniform(-1,1); Z1=max(rr*np.sqrt(1-ct*ct),1e-7)*np.exp(1j*rng.uniform(-3,3)); u,ga,gu,V0,asym,e=geom(Lam,a,Z1)
        zc=rr*ct if near else rng.uniform(-.5,.5); r=np.hypot(abs(Z1),zc); V=V0.copy()
        if abs(Z1)<4: V[0,0]+=Ptot(xi+zc,abs(Z1))
        Vi=np.linalg.inv(V); R['V']=min(R['V'],np.linalg.eigvalsh(V)[0]); R['asym']=max(R['asym'],asym); R['inv']=max(R['inv'],e); R['ga']=max(R['ga'],np.sqrt(abs(np.sum(Vi*np.outer(ga,ga.conj())))/eps**2)); R['cross']=max(R['cross'],abs(Vi[0]@ga)/eps**2)
        c0,c1,c2=cut(2*Lam*r-1); ps=r*c0; ps1=c0+r*c1*2*Lam; ps2=2*c1*2*Lam+r*c2*4*Lam**2
        X,X1,X2=cut((ab-2*A1)/A1); X1/=A1; X2/=A1**2
        La=np.real(np.sum(Vi*np.outer(ga,ga.conj())))*(X2+X1/ab); cr=8*np.real((Vi[:,0]@(X1*np.conj(a)/(2*ab)*ga))*ps1*Z1/(2*r))
        Dc=X*Vi[0,0]*(ps2+2*ps1/r)+cr+ps*La
        F2=1+abs(u)**2+ab**4; ww=np.conj(u)*gu+2*np.conj(a*a)*a*ga
        D1=4*np.real(np.sum(Vi*(np.outer(gu,gu.conj())+4*ab**2*np.outer(ga,ga.conj()))))/F2-4*np.real(np.sum(Vi*np.outer(ww,ww.conj())))/F2**2
        if r<=.5/Lam:
            if ab<=2*A1: R['B']=min(R['B'],Dc)
            elif X>1e-3: R['ratio']=min(R['ratio'],Dc/X)
            else: R['tail']=min(R['tail'],Dc)
        else: R['off']=max(R['off'],abs(Dc)); R['p1']=min(R['p1'],D1)
    return R,eps
for Lam,A1 in ((20,8.),(40,12.),(80,19.),(160,30.)):
    R,eps=run(Lam,A1,700)
    print("log t = %3d, eps = %.0e, 4<|a|<%d: least eigenvalue of V %.2f; |da|/eps <= %.2f, |<da,dX_1>|/eps^2 <= %.2f; symmetry defect %.0e, inversion error %.0e"%(Lam,eps,3*A1,R['V'],R['ga'],R['cross'],R['asym'],R['inv']))
    print("    on B: min Delta psi_c = %.2f (|a|<=2A_1), min Delta psi_c/chi_A = %.2f (2A_1<|a|<3A_1, chi_A>1e-3), min Delta psi_c = %.0e (chi_A<1e-3)"%(R['B'],R['ratio'],R['tail']))
    print("    off B: max|Delta psi_c| = %.0f, min Delta Psi_1 = %.1e: C_1 = %.2f suffices"%(R['off'],R['p1'],np.log((R['off']+1)/R['p1'])/np.log(Lam)))
