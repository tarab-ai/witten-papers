# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""FLOATING POINT CHECKS of the algebra of proof3.md, Sections 4, 5 (independent of nk.py, const_mid.py): random trigonometric polynomials on T^2 with polynomial t-dependence.
(1) Phi(y + phi v)/phi = r + Lam v + phi B(v) + phi^2 C(v);  (2) the formulas of Lemma 5.2;  (3) Theta(Cu) = C Theta u + tau_t C_t Lb u - (1 + tau_t d_t)[tau^2(2 grad C.grad u + Lap C u)];
(4) Lemma 5.1 (b) with weights; (5) products."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../local-model'))
import numpy as np
from base import PSI
rng=np.random.default_rng(3); L=48; q=np.fft.fftfreq(L,1/L); K1,K2=q[:,None]-q[None]/2,np.sqrt(.75)*np.broadcast_to(q[None],(L,L)); KK=K1**2+K2**2
hat=lambda f:np.fft.fft2(f); inv=lambda f:np.fft.ifft2(f).real
def rnd(n,K): c=rng.normal(size=(n,L,L))+1j*rng.normal(size=(n,L,L)); c*=(KK<=K*K)*np.exp(-.5*np.sqrt(KK)); return np.fft.ifft2(c).real*L*L/10
d=lambda f,a:inv(1j*(K1 if a==0 else K2)*hat(f)); lap=lambda f:inv(-KK*hat(f)); psi=lambda a,b,c:np.einsum('ijkl,ixy,jxy,kxy->lxy',PSI,a,b,c,optimize=True)
# jets in t: lists [f, f', f'', f''']
mk=lambda n,K:[rnd(n,K) for _ in range(4)]
tau,mu,mup,tt,gam,gamp=.03,.3,.2,.07,.8,-.4; tau1=-mu*tau; T2=[tau**2,2*tau*tau1,2*(tau1**2+tau*(-mup*tau-mu*tau1))]      # tau^2 and its derivatives
def mulj(s,f): n=len(f); from math import comb; return [sum(comb(k,i)*(s[i] if i<len(s) else 0.)*f[k-i] for i in range(k+1)) for k in range(min(n,3))]
Lb=lambda f:[a-b for a,b in zip(f,mulj(T2,[lap(x) for x in f]))]            # jets of Lb f
def prod(F,*A):                                                              # jets of a multilinear expression, orders 0, 1
    v0=F(*[a[0] for a in A]); v1=sum(F(*[a[1] if i==j else a[0] for i,a in enumerate(A)]) for j in range(len(A))); return [v0,v1]
th=lambda f:f[0]+tt*f[1]; Th=lambda f:th(Lb(f)); no=lambda x:np.sqrt((x*x).sum(0).mean()); mx=lambda x:abs(x).max()
y,v=mk(7,5),mk(7,5); phi=[.7,.7*(gam-1),.7*((gam-1)**2+gamp)]
P=lambda y:psi(y[0]+y[1],d(y[0],0),d(y[0],1)); ph=mulj(phi,v); Y=y[0]+y[1]; z=v[1]+gam*v[0]; y1,y2,v1,v2=d(y[0],0),d(y[0],1),d(v[0],0),d(v[0],1)
lhs=P([a+b for a,b in zip(y[:3],ph)])/phi[0]; rhs=P(y)/phi[0]+psi(z,y1,y2)+psi(Y,v1,y2)+psi(Y,y1,v2)+phi[0]*(psi(Y,v1,v2)+psi(z,v1,y2)+psi(z,y1,v2))+phi[0]**2*psi(z,v1,v2); print('(1) %.1e'%(mx(lhs-rhs)/mx(lhs)))
b=Lb(v); Li=lambda f:inv(hat(f)/(1+tau**2*KK)); om=lambda f:f-Li(f); e=th(b); zj=[v[1]+gam*v[0],v[2]+gam*v[1]+gamp*v[0]]; zb=b[1]+gam*b[0]; ze=(b[1]+tt*b[2])+gam*e
print('(2) %.1e'%(mx(Lb(zj)[0]-(zb+2*mu*om(b[0])))/mx(zb)),end=' '); eL=[b[0]+tt*b[1]][0]; full=ze+tt*gamp*b[0]+2*mu*om(e)+tt*(2*mup*om(b[0])-4*mu**2*om(Li(b[0]))); print('%.1e'%(mx(Th(zj)-full)/mx(full)))
C,u=mk(7,4),mk(7,5); w0=rnd(7,3); F=lambda c,x:psi(c,x,w0); Cu=prod(F,C,u); G=lambda c,x:2*(F(d(c,0),d(x,0))+F(d(c,1),d(x,1)))+F(lap(c),x)      # w0 constant in t; its derivatives are avoided by taking w0 constant in x below
w0=np.ones_like(w0)*rng.normal(size=(7,1,1)); Cu=prod(F,C,u); Gj=prod(G,C,u); r=[T2[0]*Gj[0],T2[1]*Gj[0]+T2[0]*Gj[1]]; print('(3) %.1e'%(mx(Th(Cu)-(F(C[0],Th(u))+tt*F(C[1],Lb(u)[0])-th(r)))/mx(Th(Cu))))
wr=[0,0]
for _ in range(300):
    g=rnd(1,rng.integers(1,5))[0]; W=np.exp(g/abs(g).max()*rng.uniform(.2,3)); t_=rng.uniform(.02,.5); dl=t_*np.hypot(d(np.log(W),0),d(np.log(W),1)).max()
    if dl>=.95: continue
    f=rnd(1,rng.integers(1,12)); u_=inv(hat(f)/(1+t_*t_*KK)); wr[0]=max(wr[0],no(W*u_)*(1-dl**2)/no(W*f)); wr[1]=max(wr[1],np.hypot(no(W*t_*d(u_,0)),no(W*t_*d(u_,1)))*2*(1-dl)/no(W*f))
print('(4) quotients to the bounds (must be <= 1): %.3f %.3f'%tuple(wr)); bst=0.
for _ in range(200):
    t_=rng.uniform(.05,.6); Kx=np.sqrt(((1+t_*t_*KK)**-2.).sum()); lb=lambda f:f-t_*t_*lap(f); a,b_=rnd(7,rng.integers(1,10)),rnd(7,rng.integers(1,10)); c=rng.normal(size=(7,1,1)); c=c/np.sqrt((c*c).sum())*np.ones((7,L,L)); bst=max(bst,no(lb(psi(c,a,b_)))/(6*Kx*no(lb(a))*no(lb(b_))))
print('(5) products, quotient to the bound 6 K_x (must be <= 1): %.3f'%bst)
