# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles. It has nothing to do with cryptography, code-breaking or security.
# Numerical and symbolic TESTS (not proofs) of statements proved in five-points.md.
import numpy as np, sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
# 1. Lemma 3.7 (three annuli): E_l = variance on L^l<r<L^(l+1), measure r^3 dr, of a r^c + b r^(-2-c); (E_1+E_-1)/E_0 >= 3 if L^c is large.
def I(p,l,L):
    a,b=L**l,L**(l+1); q=p+4
    return (np.log(b/a) if abs(q)<1e-12 else (b**q-a**q)/q)/L**(4*l)
def worst(c,L):
    w=np.inf
    s=np.sqrt(I(2*c,0,L)); u=np.sqrt(I(-4-2*c,0,L))
    for th in np.linspace(0,np.pi,2001):
        a,b=np.cos(th)/s,np.sin(th)/u
        y=[a*a*I(2*c,l,L)+2*a*b*I(-2,l,L)+b*b*I(-4-2*c,l,L) for l in (-1,0,1)]; w=min(w,(y[0]+y[2])/y[1])
    return w
print("1. min over (a,b) of (E_1+E_-1)/E_0, with L=5^(1/c), c = 0.25, 0.5, 1, 2, 4:",*[round(float(worst(c,5**(1/c))),2) for c in (0.25,0.5,1.0,2.0,4.0)])
# 2. Gibbons-Hawking: w = tau^theta - V*tau, F=*dV: dw = dtau^theta - V^-1 div(V^2 tau) vol; and div(V^2 d(H/V))=V Lap H - H Lap V.
x=sp.symbols('x y z'); V,H=[sp.Function(n)(*x) for n in 'VH']; T=[sp.Function('t%d'%i)(*x) for i in range(3)]
div=lambda u:sum(sp.diff(u[i],x[i]) for i in range(3)); lap=lambda f:sum(sp.diff(f,v,2) for v in x)
print("2. identities:",sp.simplify(2*sum(sp.diff(V,x[i])*T[i] for i in range(3))+V*div(T)-div([V**2*c for c in T])/V)==0,
      sp.simplify(div([V**2*sp.diff(H/V,v) for v in x])-V*lap(H)+H*lap(V))==0)
# 3. Lemma 4.4, radial part: b=rho V^2 tau_rho, V=log(t/rho)/pi+1. Lowest mode of -t^2 (V^-4 rho^-2 b_x)_x = lam V^-3 b, x=log rho,
#    zero derivative at rho=1, b=0 at rho=t (shooting). Expected: lam bounded below, mass in rho<=eps t of order 1/log(1/eps)^2, uniformly in t.
def shoot(lam,t,dense=False):
    X=np.log(t); W=lambda s:(X-s)/np.pi+1
    g=lambda s,y:[W(s)**4*y[1]*np.exp(2*(s-X)),-lam*y[0]/W(s)**3]
    return solve_ivp(g,(0,X),[1,0],rtol=1e-10,atol=1e-13,dense_output=dense)
print("3. t, t^2*lowest eigenvalue, mass of the lowest mode in rho<=0.1t, 0.01t, 0.001t; last: times log(1/eps)^2")
for t in (1e2,1e3,1e4,1e6,1e8,1e12):
    F=lambda l:shoot(l,t).y[0,-1]; hi=0.2
    while F(hi)>0: hi*=1.3
    lam=brentq(F,hi/1.3 if hi>0.2 else 0,hi); s=shoot(lam,t,True); X=np.log(t)
    xs=np.linspace(0,X,40001); d=s.sol(xs)[0]**2*((X-xs)/np.pi+1)**-3; d/=d.sum()
    m=[d[xs<=X+np.log(e)].sum() for e in (0.1,0.01,0.001)]
    print(f"   {t:.0e} {lam:8.4f}  ",*[f"{z:.4f}" for z in m],"  ",*[f"{z*np.log(e)**2:.2f}" for z,e in zip(m,(0.1,0.01,0.001))])
# 4. Two-centre space, harmonic form G=d(((V1-V2)/V)theta-..): |G|^2=2 V |d((V1-V2)/V)|^2; V=ell+1/(2r1)+1/(2r2), centres at distance 0.4.
def normG(ell,c=0.2,n=700):
    from numpy.polynomial.legendre import leggauss
    m,wm=leggauss(n); w=np.linspace(-14,9,4001); s=np.exp(w); tot=0.  # prolate coordinates r1+r2=2c cosh(xi), r1-r2=2c m
    ch=1+s; r1=c*(ch[:,None]+m); r2=c*(ch[:,None]-m); V1,V2=1/(2*r1),1/(2*r2); V=ell+V1+V2; f=(V1-V2)/V
    fm=np.gradient(f,m,axis=1,edge_order=2); fx=np.gradient(f,w,axis=0,edge_order=2)/s[:,None]
    e=V*((ch[:,None]**2-1)*fx**2+(1-m**2)*fm**2)*c     # |df|^2 dvol = c[(X^2-1)f_X^2+(1-m^2)f_m^2]dX dm dphi
    return 2*np.pi*np.trapezoid((e*wm).sum(1)*s,w)
print("4. int V|d((V1-V2)/V)|^2 d^3x / (2 pi), ell = 1, 10, 100 (constant expected: a self-intersection number):",*[round(float(normG(l)/(2*np.pi)),3) for l in (1,10,100)])
# 5. Lemma 2.5 (b): V = l + 1/(2r1)+1/(2r2), a = A(d/dphi) = (cos t1 + cos t2)/2 (vanishes at x=0): the terms of L_Y g in an orthonormal frame.
def terms(l,c=0.2):
    rho=np.exp(np.linspace(-16,0.7,900))[:,None]; d=np.exp(np.linspace(-16,0.7,900)); x=np.concatenate([c-d,c+d])[None,:]
    r1,r2=np.hypot(rho,x-c),np.hypot(rho,x+c); V=l+.5/r1+.5/r2
    Vr=-.5*rho/r1**3-.5*rho/r2**3; Vx=-.5*(x-c)/r1**3-.5*(x+c)/r2**3; a=.5*(x-c)/r1+.5*(x+c)/r2
    ar=-.5*(x-c)*rho/r1**3-.5*(x+c)*rho/r2**3; ax=.5*rho**2/r1**3+.5*rho**2/r2**3
    dV,da=np.hypot(Vr,Vx),np.hypot(ar,ax); return [round(float(q.max()),2) for q in (rho*dV/V,abs(a)*dV/V**2,da/V)]
print("5. sup of |Z||dV|/V, |a||dV|/V^2, |da|/V for l = 1, 10, 100, 1000:",*[terms(l) for l in (1,10,100,1000)])
