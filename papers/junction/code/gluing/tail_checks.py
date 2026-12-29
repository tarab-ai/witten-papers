# Context (true and complete): mathematics, calibrated geometry (Cayley four-folds in flat eight-space, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""Checks for proof4.md, Section 3.  1: exact algebra (sympy).  2-4: FLOATING POINT.
 1. T_+ of (3.1) solves (2.2) with e^{2t} in place of m_1; the jump of Q is that of the vacua
 2. comparison functions of 3.6: B(beta_2) <= -(1/4) a^2 s X^{-5/4} for h > 2;  B(beta_1) <= 0 for s < del/4
 3. the powers of Section 6
 4. independent numerical solution of the linear wall for finite a: the scalar equation (3.3) for g on h > 0, x-independent, with the values of (1.3)
    at h = 0; size of g - 1 at the caps against a^{-2} c_1/S"""
import numpy as np, sympy as sp
y,h,a=sp.symbols('y h a',positive=True); c1=-sp.sqrt(3)/2; e2t=sp.exp(2*h)/a**2; S=sp.sqrt(y**2+e2t)
P=c1*sp.exp(h)/S/a**2; Q=sp.I*c1*sp.exp(-h)*(y/S-1); D=lambda f:-sp.I*sp.diff(f,y); Db=lambda f:sp.I*sp.diff(f,y)
r1=sp.simplify(sp.diff(P,h)-P+e2t*D(Q)); r2=sp.simplify(sp.diff(Q,h)+Q-Db(P)); om=sp.exp(2*sp.pi*sp.I/3)
print('1. residuals:',r1,r2,'; jump:',sp.simplify(sp.expand_complex(sp.conjugate(om)-om-2*sp.I*c1)))
lam=.5697006242158782; al=1/(1-lam); s=.7
print('3. mu ~ a^-%.4f; cubic %.4f; matching %.4f; turn %.4f; w(1) = a^%.4f, walls %.4f; tubes at r>1: a^%.4f'%(al,s*(3*lam-2+.15),-al*(.957-lam)+s*(.957+.15),-al+s*(1+lam+.15),al*1.15,al*1.15-3,al*2.3-4.5))
# 2
rng=np.random.default_rng(2); mx1=-9;mx2=-9
for _ in range(20000):
    A=np.exp(rng.uniform(4,40)); n=rng.integers(1,6); H=rng.uniform(2,3*np.log(A)); t=H-np.log(A); Y=np.exp(rng.uniform(-3,1.5*np.log(A))); s_=np.exp(2*t); M=8*(n+1)*np.log(A)
    X=M+Y*Y+s_+2*t; F1=-.25*X**-1.25; F2=(5/16)*X**-2.25
    # (s/(1+s) b_t)_t + s b_yy for b = X^{-1/4}
    xi=2*(1+s_); val=F1*4*s_+F2*(s_/(1+s_))*xi**2+s_*(2*F1+4*Y*Y*F2); mx2=max(mx2,val/(.25*s_*X**-1.25))
    d=.1; s1=np.exp(rng.uniform(-60,np.log(d/4))); m=1+s1; c=np.sqrt(d/8); v=-(2-d)*(d-2*s1/m)/m+2*c*c; mx1=max(mx1,v)
print('2. max of B beta_2/(s X^{-5/4}/4): %.4f (must be <= -1); max of the factor in B beta_1: %.4f (must be <= 0)'%(mx2,mx1))
# 4: Fourier in y: ghat(xi,h), equation (e^{2h}/m g')' = xi^2 e^{2h} g, decaying; boundary value from the exact wall at h=0
from scipy.special import iv as Iv
from scipy.integrate import solve_ivp
nu=np.arange(-60,61)+1/3
def g0(Y):
    Y=abs(Y); return np.exp(-1j*0)*(Iv(abs(nu),Y)*np.exp(1j*nu*np.pi/2)).sum() if Y<30 else 1
yy=np.linspace(-30,30,6001); G=np.array([g0(t) if t>=0 else np.conj(g0(t)) for t in yy])-1     # P-1 on h=0 (upper branch)
dy=yy[1]-yy[0]
for la in (4.,6.):
    am=np.exp(-2*la); out=[]
    xis=np.concatenate([np.geomspace(1e-4,.05,60),np.linspace(.06,8,240)]); hc=la+np.array([0.,1.,2.]); T=np.zeros((len(xis),3))
    for i,xi in enumerate(xis):
        # integrate the logarithmic derivative w = p/g, p = e^{2h}g'/m, downwards from large h:  w' = xi^2 e^{2h} - m e^{-2h} w^2
        Hm=max(la+4,la+np.log(8/xi)); m=lambda q:1+am*np.exp(2*q); W0=-xi*np.exp(Hm)/np.sqrt(am)*1.0 if False else -xi*np.exp(2*Hm)/np.sqrt(m(Hm))
        so=solve_ivp(lambda q,u:[xi*xi*np.exp(2*q)-m(q)*np.exp(-2*q)*u[0]**2,m(q)*np.exp(-2*q)*u[0]],[Hm,0],[W0,0.],method='LSODA',rtol=1e-9,atol=1e-12,dense_output=True)
        T[i]=np.exp(so.sol(hc)[1]-so.sol(0.)[1])
    gh=np.array([(G.real*np.cos(xi*yy)).sum()*dy for xi in xis])
    for Y in (1.,4.):
        for k,t in enumerate((0.,1.,2.)):
            val=np.trapezoid(np.cos(xis*Y)*gh*T[:,k],xis)/np.pi; pred=-np.sqrt(3)/2*am/np.sqrt(Y*Y+np.exp(2*t)); print('4. log a = %g, t = %g, y = %g: Re(g-1) = %.3e, a^-2 c_1/S = %.3e, ratio %.3f'%(la,t,Y,val,pred,val/pred))
