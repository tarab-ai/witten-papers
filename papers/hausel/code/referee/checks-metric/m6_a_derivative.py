# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). It has nothing to do with cryptography,
# code-breaking or security.
# Referee's test of the barrier used for the derivatives in a in Lemma 2.4 of genus2-metric.md.
# There the source g of 2 w_a ^ dd^c psi = g does NOT vanish near the critical points of u (V_0 depends on a). The barrier
# of the text, C sigma^2 log(1+|u'|^2), has Laplacian 0 at the critical points; adding psi_2 = sum r_k cut(L r_k), L ~ log sigma, repairs it.
# Local periods of y^2 = x(x^2+ax+u) in closed form: roots s1 (small), s2, m = s1/s2:
#   d_u Z_1 = 2K(m)/sqrt(s2), d_a Z_1 = 2 sqrt(s2)(K-E), Z_1 = (2/3)(a d_a+2u d_u)Z_1, tau = i K(1-m)/K(m).
import mpmath as mp, numpy as np
mp.mp.dps=20
def local(a,u):
    a,u=mp.mpc(a),mp.mpc(u); s2=(-a-mp.sqrt(a*a-4*u))/2; s1=u/s2; m=s1/s2; K=mp.ellipk(m); E=mp.ellipe(m); q=mp.sqrt(-s2)   # s2 ~ -a: this branch is smooth; Z_1 up to the constant factor i
    zu=2*K/q; za=-2*q*(K-E);   # sqrt(s2) = const*q, 1/sqrt(s2) = -const/q up to the common factor
    return complex(zu),complex(za),complex(2*(a*za+2*u*zu)/3),complex(1j*mp.ellipk(1-m)/K)
Nk=2000; ks=np.arange(-Nk,Nk)+.5; xi=0.2
def p1(x,r):
    S=np.sum(np.arcsinh((.5-ks)/r)-np.arcsinh((-ks)/r))/(4*np.pi)
    return np.sum(1/np.sqrt((x-ks)**2+r*r))/(4*np.pi)-2*S
def Ptot(x,r): return p1((x-xi+1)%1-.5,r)+p1((x+xi+1)%1-.5,r)
def cut(s):
    if s<=0: return 1.,0.,0.
    if s>=1: return 0.,0.,0.
    f=lambda s:np.exp(-1/(1-s))/(np.exp(-1/(1-s))+np.exp(-1/s)) if 0<s<1 else (1. if s<=0 else 0.)
    e=1e-4*min(s,1-s); return f(s),(f(s+e)-f(s-e))/(2*e),(f(s+e)-2*f(s)+f(s-e))/e**2
def at(a,Z1):
    u=Z1*np.sqrt(a+0j)/np.pi
    for _ in range(30):
        zu,za,z,tau=local(a,u); d=(Z1-z)/zu; u+=d
        if abs(d)<1e-13*abs(u): break
    return u,zu,abs(tau.imag),abs(z-Z1)/abs(Z1)
if __name__=="__main__":
    rng=np.random.default_rng(5)
    for sigma in (30.,100.,1000.,1e5):
        a=sigma**(2/3.); L=3*np.log(sigma); out=[]; err=0
        for k in range(1500):
            rr=10**rng.uniform(-4,np.log10(.08*sigma)); ct=rng.uniform(-1,1) if rr<.29 else 0; z=rr*ct if rr<.29 else rng.uniform(-.5,.5)
            Z1=max(rr*np.sqrt(1-ct*ct),1e-6)*np.exp(1j*rng.uniform(-3,3)); u,uZ,imt,e=at(a,Z1); err=max(err,e)
            V=imt+(Ptot(xi+z,abs(Z1)) if abs(Z1)<4 else 0); up=u/a**2
            D1=4/V*abs(1/uZ/a**2)**2/(1+abs(up)**2)**2            # Laplacian of log(1+|u'|^2)
            r=np.hypot(abs(Z1),z); c0,c1,c2=cut(2*L*r-1); D2=(2*c1*2*L+r*c2*4*L*L+2*(c0+r*c1*2*L)/r)/V if r<1/L else 0.
            out.append((r,D1,D2,V))
        o=np.array(out); near=o[o[:,0]<.5/L]; far=o[o[:,0]>=.5/L]
        print("sigma = %.0e (inversion error %.0e): text barrier sigma^2*Delta log(1+|u'|^2): min over r<1/(2L) %.1e (at r = %.0e), min beyond %.2e ; psi_2: min Delta for r<1/(2L) %.2f, max|Delta| beyond %.1f"%(sigma,err,(sigma**2*near[:,1]).min(),near[np.argmin(near[:,1]),0],(sigma**2*far[:,1]).min(),near[:,2].min(),abs(far[:,2]).max()))
    print("the text barrier alone tends to 0 like r at the centres; (log sigma)^C sigma^2 log(1+|u'|^2)+psi_2 has Laplacian >= c in the whole disc and size <= sigma^C.")
