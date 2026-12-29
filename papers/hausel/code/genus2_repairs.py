# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles. It has nothing to do with cryptography, code-breaking or security.
# Checks of the formulas used in the repairs after referee/report3-metric.md.
import numpy as np, itertools
from fractions import Fraction as F
from scipy.special import k0,k1
rng=np.random.default_rng(5); tp=2*np.pi
# One node, period 1, centres q_k:  P = sum_k sum_{n>0} (1/pi)... normalized to V = Im tau+P, tau_11 = (K/2 pi i) log Z_1+..., K centres.
NM=400; n=np.arange(1,NM+1)
def hP(x,r,cs):    # h', r d_r h', P=-h''
    h1=a=P=0.
    for q in cs:
        c,s=np.cos(tp*n*(x-q)),np.sin(tp*n*(x-q)); K0,K1=k0(tp*n*r),k1(tp*n*r)
        P+=(1/np.pi)*np.sum(K0*c); h1-=(1/np.pi)*np.sum(K0*s/(tp*n)); a+=(1/np.pi)*np.sum(r*K1*s)
    return h1,a,P
# homogeneous prepotential of degree 2 in Z=(Z1,Z2,Z3):  F = Z.T0.Z/2 + (K/4 pi i) Z1^2 log(Z1/Z2) + e Z1 Z3^2/Z2 ...; tau = Hessian (degree 0)
R0=rng.normal(size=(3,3)); T0=1j*(R0@R0.T+3*np.eye(3))+0.3*(R0+R0.T)
def tau(Z,K):
    Z1,Z2,Z3=Z; k=K/(tp*1j); L=np.log(Z1/Z2); e=0.2+0.1j
    t=T0.astype(complex).copy()
    t[0,0]+=k*(L+1.5); t[0,1]+=-k*Z1/Z2; t[1,0]=t[0,1]; t[1,1]+=k*Z1**2/(2*Z2**2)
    t[0,2]+=2*e*Z3/Z2; t[2,0]=t[0,2]; t[0,1]+=-e*Z3**2/Z2**2; t[1,0]=t[0,1]; t[1,2]+=-2*e*Z1*Z3/Z2**2; t[2,1]=t[1,2]; t[2,2]+=2*e*Z1/Z2; t[1,1]+=2*e*Z1*Z3**2/Z2**3
    return t
e1=np.array([1.,0,0])
def flat(Z,x,psi,K,cs):
    t=tau(Z,K); h1,_,_=hP(x[0],abs(Z[0]),cs); xs=x-np.linalg.solve(t.imag,e1)*h1; return xs,psi+t.real@(x-xs)
def model(Z,xs,ps,K,cs,x0):
    t=tau(Z,K); G=np.linalg.inv(t.imag)[:,0]; x1=x0[0]
    for _ in range(60):
        h1,_,P=hP(x1,abs(Z[0]),cs); x1-=(x1-G[0]*h1-xs[0])/(1+G[0]*P)
    h1=hP(x1,abs(Z[0]),cs)[0]; x=xs+G*h1; return x,ps-t.real@(x-xs)
print("1. scaling field Y in the exact model (flat coordinates constant, Z -> sZ): Y(x_k) = V^{k1} a_1, (dpsi_j+A_j)(Y) = 0, a_1 = r d_r h'")
for K,cs in ((1,[.5]),(2,[.2,-.2])):
    m1=m2=0
    for _ in range(40):
        Z=np.array([10**rng.uniform(-2,0)*np.exp(1j*rng.uniform(0,.3)),(6+rng.normal())*np.exp(.2j),(2+rng.normal())*np.exp(.4j)])
        x=rng.uniform(-.5,.5,3); psi=rng.uniform(0,1,3); xs,ps=flat(Z,x,psi,K,cs); d=1e-5
        (xp,pp),(xm,pm)=model(Z*np.exp(d),xs,ps,K,cs,x),model(Z*np.exp(-d),xs,ps,K,cs,x)
        t=tau(Z,K); _,a,P=hP(x[0],abs(Z[0]),cs); V=t.imag+P*np.outer(e1,e1); dx=(xp-xm)/(2*d); dp=(pp-pm)/(2*d)
        m1=max(m1,abs(dx-np.linalg.inv(V)[:,0]*a).max()); m2=max(m2,abs(dp+t.real@dx).max())   # A(Y) = Re tau dx(Y); A_P(Y) = 0 (no angle)
    print("   centres",cs,": largest deviations %.1e, %.1e"%(m1,m2))
mx=max(abs(hP(x,r,[.5])[1]) for r in (1e-2,.1,.5,1,2) for x in np.linspace(-.5,.5,101)); print("   sup|a_1| (one centre) = %.3f"%mx)
print("2. the two maps to W: 1/V^{11}-V_W does not contain P; dR_1(Y)-Y_W = V^{11}a_1(theta_1 (1/V_W) d_x + theta_2 d_psi), theta = O(eps^2)")
for eps in (1e-1,1e-2,1e-3):
    w=0
    for _ in range(50):
        T=T0.copy(); T[0,1:]*=eps; T[1:,0]*=eps; tW=T0[0,0]+0; T[0,0]=tW+eps**2*(.4+.3j); P=10**rng.uniform(-1,4)
        V=T.imag+P*np.outer(e1,e1); Vi=np.linalg.inv(V); VW=tW.imag+P
        th1=VW-1/Vi[0,0]; th2=(tW.real*Vi[0,0]-T.real[0]@Vi[:,0])/Vi[0,0]
        S=np.linalg.inv(T.imag); th1b=tW.imag-1/S[0,0]; assert abs(th1-th1b)<1e-6*max(1,P)*1e-3+1e-9
        w=max(w,abs(th1b)/eps**2,abs(th2)/eps**2)
    print("   eps = %.0e: sup |theta|/eps^2 = %.3f"%(eps,w))
print("3. discs around the two singular fibres of W_a, |a| = 1 (sigma = 1): value of the vanishing period of one fibre at the other")
def per(f,p,q,N=4000):   # 2 int_p^q sqrt(f), both ends branch points or regular; tanh-sinh free: substitution by cos
    th=(np.arange(N)+.5)*np.pi/N; z=(p+q)/2+(q-p)/2*(-np.cos(th)); v=f(z); s=np.sqrt(v+0j)
    for i in range(1,N):
        if abs(s[i]+s[i-1])<abs(s[i]-s[i-1]): s[i]=-s[i]
    return 2*np.sum(s*(q-p)/2*np.sin(th))*np.pi/N
g=lambda u:(lambda z:z**4+z**2+u); z0=np.sqrt(-.5+0j)
print("   genus 2 : |Z_(1)| on D_2 = %.4f, |Z_(2)| on D_1 = %.4f"%(abs(per(g(.25),-z0,z0)),abs(per(g(0),0,1j))))
s6=lambda u:(lambda x:(x**2+x+u)/x)
print("   6 points: |Z_(1)| on D_2 = %.4f, |Z_(2)| on D_1 = %.4f"%(abs(per(s6(.25),0,-.5+0j)),abs(per(s6(0),0,-1+0j))),"(any c_0 below half of these keeps the discs |Z_(i)| < c_0 sigma disjoint)")
print("4. canonical section S_0+dZ_eta over the deep line, Gamma_0 = <c1,c2>, <c1,c2> = 1")
br=lambda v,w:v[0]*w[1]-v[1]*w[0]; c1,c2=(1,0),(0,1)
def ok(eta,k1,k2,e1_,e2_):   # increments around D_1 (T_c1^k1), D_2 (T_c2^k2) must cancel the shifts of the sheet modulo multiples of c_i in Gamma_0
    a=k1*br(eta,c1)+F(e1_,2); b=k2*br(eta,c2)+F(e2_,2); return a.denominator==1 and b.denominator==1
def classes(k1,k2,e1_,e2_):
    G=[F(i,8) for i in range(8)]; return [(str(x),str(y)) for x in G for y in G if ok((x,y),k1,k2,e1_,e2_)]
for nm,k1,k2,sh in (("genus 2 (T_c1, T_c2^2), sheet shifted by e1 c1/2 and by c2/2",1,2,((0,1),(1,1))),("6 points (T_c1^2, T_c2), sheet shifted by 0 and by e2 c2/2",2,1,((0,0),(0,1)))):
    for s in sh:
        cl=classes(k1,k2,*s); neg=[(str((-F(x))%1),str((-F(y))%1)) for x,y in cl]
        print("   %s: shifts %s -> eta mod Gamma_0: %s ; inversion: %s"%(nm,s,cl,[cl.index(q) for q in neg]))
