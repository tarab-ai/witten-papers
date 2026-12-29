# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). It has nothing to do with cryptography,
# code-breaking or security.
# Referee, second pass: the map R_* of genus2-metric.md 3.1. Own code; h' from lattice sums (not from Bessel series).
import numpy as np
N=3000; ks=np.arange(-N,N)+.5; tp=2*np.pi
def S(x,r): return np.sum(np.arcsinh((x-ks)/r)-np.arcsinh(-ks/r))/(2*tp)
def h1c(x,r): x=(x+.5)%1-.5; return -(S(x,r)-2*x*S(.5,r))                       # centre 1/2, h' odd, period 1
def h1(x,r,cs): return sum(h1c(x-q+.5,r) for q in cs)
def a1(x,r,cs,d=1e-4): return (h1(x,r*np.exp(d),cs)-h1(x,r*np.exp(-d),cs))/(2*d)
def P(x,r,cs,d=1e-4): return -(h1(x+d,r,cs)-h1(x-d,r,cs))/(2*d)
rng=np.random.default_rng(2); T0=np.array([[.3+2.4j,0,0],[0,.2+1.3j,.1+.2j],[0,.1+.2j,-.1+1.7j]])
def tauM(Z,K,e):    # degree 0, symmetric; tau_11-tau_W = O(e^2), tau_1j = O(e)
    t=T0.copy(); z=Z[0]/Z[1]; w=Z[2]/Z[1]
    t[0,0]+=K/(tp*1j)*np.log(z)+e*e*(.5+.4j)*w; t[0,1]=t[1,0]=e*(.6-.3j)*w; t[0,2]=t[2,0]=e*(.2+.5j)*(1+w); return t
def tauW(Z,K): return T0[0,0]+K/(tp*1j)*np.log(Z[0]/Z[1])      # same scale Z_1/sigma, sigma ~ Z_1-size of a (weight 1)
e1=np.array([1.,0,0])
def M_flat(Z,x,ps,K,cs,e): t=tauM(Z,K,e); xf=x-np.linalg.solve(t.imag,e1)*h1(x[0],abs(Z[0]),cs); return xf,ps+t.real@(x-xf)
def M_gh(Z,xf,pf,K,cs,e,x0):
    t=tauM(Z,K,e); G=np.linalg.solve(t.imag,e1); x=x0; r=abs(Z[0])
    for _ in range(50):
        d=(x-G[0]*h1(x,r,cs)-xf[0])/(1+G[0]*P(x,r,cs)); x-=d
        if abs(d)<1e-14: break
    X=xf+G*h1(x,r,cs); return X,pf-t.real@(X-xf)
def W_flat(Z,x,p,K,cs): t=tauW(Z,K); xf=x-h1(x,abs(Z[0]),cs)/t.imag; return np.array([xf,p+t.real*(x-xf)])
def cut(s):
    if s<=.5: return 1.
    if s>=1: return 0.
    u=2*s-1; return np.exp(-1/(1-u))/(np.exp(-1/(1-u))+np.exp(-1/u))
def Rstar(Z,x,ps,K,cs,e,c0):     # W-flat coordinates of R_*, and of R
    xf,pf=M_flat(Z,x,ps,K,cs,e); R=np.array([xf[0],pf[0]]); R1=W_flat(Z,x[0],ps[0],K,cs); return R+cut(abs(Z[0])/(c0*abs(Z[1])))*(R1-R),R,R1
print("1. (3.0) and (R4): Y along the exact model of M (flat coordinates fixed, Z -> e^s Z)")
for K,cs in ((1,[.5]),(2,[0.,.5]),(2,[.2,-.2])):
    m0=mR=mE=0; big=0
    for k in range(60):
        e=10**rng.uniform(-2,-.5); r=10**rng.uniform(-3,.6); Z=np.array([r*np.exp(.3j*rng.random()),20*np.exp(.2j),9*np.exp(.5j)]); x=rng.uniform(-.45,.45,3); ps=rng.uniform(0,1,3); c0=.2   # shell 2 <= r <= 4
        Rs,R,R1=Rstar(Z,x,ps,K,cs,e,c0); tM,tW=tauM(Z,K,e),tauW(Z,K); iM,iW=np.linalg.inv(tM.imag),1/tW.imag; hh=h1(x[0],r,cs)
        m0=max(m0,abs(R1-R-np.array([(iM[0,0]-iW)*hh,(tW.real*iW-(tM.real@iM)[0,0])*hh])).max())
        xf,pf=M_flat(Z,x,ps,K,cs,e); d=1e-4; q=[]
        for s in (d,-d):
            X,p=M_gh(Z*np.exp(s),xf,pf,K,cs,e,x[0]); q.append(Rstar(Z*np.exp(s),X,p,K,cs,e,c0))
        dRs=(q[0][0]-q[1][0])/(2*d); dR=(q[0][1]-q[1][1])/(2*d); mR=max(mR,abs(dR).max())
        # formula: E = V_M^{11} a_1 (th1 V_W^{-1} d_x^hor + th2 d_psi) in GH frame of W -> flat coordinates of W
        VM=tM.imag+P(x[0],r,cs)*np.outer(e1,e1); Vi=np.linalg.inv(VM); VW=tW.imag+P(x[0],r,cs); s_=np.linalg.solve(VM[1:,1:],VM[1:,0])
        th1=VW-1/Vi[0,0]; th2=tW.real-tM.real[0,0]+tM.real[0,1:]@s_; f=Vi[0,0]*a1(x[0],r,cs)
        dx=f*th1/VW; dp=f*th2-tW.real*dx                                      # d_x^hor = d_x - Re tau_W d_psi
        xW=dx*(1+P(x[0],r,cs)*iW); E=np.array([xW,dp+tW.real*(dx-xW)])         # differential of W_flat at fixed Z
        chi=cut(r/(c0*20)); mE=max(mE,abs(dRs-chi*E).max()/e**2); big=max(big,np.hypot(dx*VW**.5,(f*th2)*VW**-.5)/e**2)
    print("   centres %-12s (3.0): %.0e ; R intertwines Y, Y_W: %.0e ; (R4), dR_*(Y)-Y_W minus the formula, over eps^2: %.0e ; sup|E|/eps^2 in the metric of W: %.2e"%(cs,m0,mR,mE,big))
print("2. smoothness across D: holomorphic coordinate of the image, y_W = Im log-coordinate, at FIXED holomorphic point (y_M) of M, as r -> 0")
K,cs,e=1,[.5],.1
def yreg(c,x,r): return c*x-(-x*np.log(r)/tp*(-1)+0)*0+c*0+ (S(x,r)-2*x*S(.5,r)) - x*np.log(r)/tp   # Im tau_11 x - h', logarithm included
from scipy.optimize import brentq
cM,cW=2.41,2.40; yM=.6; prev=None
for r in (1e-1,1e-2,1e-3,1e-4,1e-6):
    f=lambda r:brentq(lambda x:yreg(cM,x,r)-yM,-.49,.49,xtol=1e-15)
    x=f(r); R1y=yreg(cW,x,r)                                                  # image under R_1
    # flat map: x_flat^M = y_M/Im tau_M -> y_W = Im tau_W * x_flat
    L=-np.log(r)/tp; Fy=(cW+L)*yM/(cM+L)
    g=1.05; d1=(yreg(cW,f(r*g),r*g)-yreg(cW,f(r/g),r/g))/(2*np.log(g))/r; d2=((cW-np.log(r*g)/tp)*yM/(cM-np.log(r*g)/tp)-(cW-np.log(r/g)/tp)*yM/(cM-np.log(r/g)/tp))/(2*np.log(g))/r
    print("   r = %.0e: d y_W/dr for R_1: %10.2e ; for the flat map R: %10.2e"%(r,d1,d2))
