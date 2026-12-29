# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). It has nothing to do with cryptography,
# code-breaking or security.
# Referee, second pass: iterated Lie derivatives of the exact model along the scaling field (genus2-metric.md 2.4),
# up to the critical points of u.  g = V(|dZ|^2+dx^2)+V^{-1}(dpsi+A)^2 written in coframe (dlog r, dtheta, dx_f, eta),
# eta = dpsi_f+Re tau dx_f, all four constant along Y_W; so L^k g = (r d_r)^k of the matrix at fixed T = Im tau, x_f.
import numpy as np
from scipy.special import k0, k1
from scipy.optimize import brentq
tp=2*np.pi; N=400; ks=np.arange(-N,N+1.)
def reg(x,r):                       # P (period 1, mean 0), h' odd, a1 = r d_r h'; one centre at x = 0, h'(0) taken from the right branch
    # P = sum 1/(4 pi R_k) - divergent mean; for r > .6 Bessel, else direct sums with tail correction
    if r>.6:
        m=np.arange(1,40); A=tp*m*r
        P=np.sum(k0(A)*np.cos(tp*m*x))/np.pi; h=-np.sum(k0(A)*np.sin(tp*m*x)/(tp*m))/np.pi; a=np.sum(r*k1(A)*np.sin(tp*m*x))/np.pi
        return P,h,a
    R=np.sqrt((x-ks)**2+r*r); L=N+.5
    P=np.sum(1/R)/(2*tp)-2*np.log(2*L/r)/(2*tp)                     # mean of the full sum over |k|<=N : (1/2pi) asinh-type, tail O(1/N^2)
    S=lambda y:np.sum(np.arcsinh((y-ks)/r)-np.arcsinh(-ks/r))/(2*tp)
    D=lambda y:np.sum(-(y-ks)/np.sqrt((y-ks)**2+r*r)+(-ks)/np.sqrt(ks**2+r*r))/(2*tp)
    h=-(S(x)-2*x*S(.5)); a=-(D(x)-2*x*D(.5)); return P,h,a
def G(r,T,xf,K):                    # matrix of g in the coframe
    f=lambda x:x-reg(x,r)[1]/T-xf
    x=brentq(f,-.5,.5,xtol=1e-15,rtol=1e-15); P,h,a=reg(x,r); V=T+P
    dx=np.array([a+h*K/(tp*T),0,T,0])/V; th=np.array([0,-((x-xf)*K/tp+a),0,1.]); e1=np.array([r,0,0,0]); e2=np.array([0,r,0,0])
    return V*(np.outer(e1,e1)+np.outer(e2,e2)+np.outer(dx,dx))+np.outer(th,th)/V,x,V
def lie(r,T,xf,K,d):                # norms of L^k g, k = 1,2,3 relative to g; centred differences in log r
    M=[G(r*np.exp(j*d),T,xf,K)[0] for j in (-2,-1,0,1,2)]; C=np.linalg.cholesky(M[2]); Ci=np.linalg.inv(C)
    D1=(M[0]-8*M[1]+8*M[3]-M[4])/(12*d); D2=(-M[0]+16*M[1]-30*M[2]+16*M[3]-M[4])/(12*d*d); D3=(-M[0]+2*M[1]-2*M[3]+M[4])/(2*d**3)
    return [np.linalg.norm(Ci@D@Ci.T,2) for D in (D1,D2,D3)]
K=1
print("check of P, h', a1 at r = .6 (sums against Bessel series), h''=-P:")
x=.23; A=reg(x,.6000001); B=reg(x,.5999999); print("   ",["%.1e"%abs(p-q) for p,q in zip(A,B)],"%.1e"%abs((reg(x+1e-4,.3)[1]-reg(x-1e-4,.3)[1])/2e-4+reg(x,.3)[0]))
# (3.0') again from the matrix: g(Y,.) consistency: dx(Y) at fixed x_f,T must be a1/V
r,T,xf=.05,3.,.1; d=1e-4; x0,V0=G(r,T,xf,K)[1:]; print("    dx(Y)-a1/V = %.1e"%((G(r*np.exp(d),T,xf,K)[1]-G(r*np.exp(-d),T,xf,K)[1])/(2*d)-reg(x0,r)[2]/V0))
print("T0 = Im tau at |Z| = sigma-scale, T = T0+(K/2pi)log(1/r) (so Lam ~ T0); sup over r in 1e-7..3 and |x| down to 1e-7:")
for T0 in (1.5,3,6,12,24,48,96):
    s=np.zeros(3); w=[None]*3
    for lr in np.linspace(np.log(1e-7),np.log(3),34):
        r=np.exp(lr); T=T0-K*lr/tp
        for xx in np.concatenate([[0],np.exp(np.linspace(np.log(1e-7),np.log(.499),22))]):
            xf=xx-reg(xx,r)[1]/T
            if not -.4999<xf<.4999: continue
            q=lie(r,T,xf,K,.02)
            for i in range(3):
                if q[i]>s[i]: s[i]=q[i]; w[i]=(r,xx)
    print("   T0 = %5.1f: |L g| %.2f, |L^2 g| %.2f, |L^3 g| %.2f ; attained at (|Z|,x) = "%(T0,*s)+" ".join("(%.0e,%.0e)"%z for z in w))
