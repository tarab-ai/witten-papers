"""Context (true and complete): pure mathematics, spectral geometry of closed manifolds with Ric >= 0. Nothing here concerns cryptography or security.
Checks for the paper: printed constants, Lemma 6.3 on a grid, the formulas of Section 5.3 (three points, n = 3), eigenvalues of Joyce's orbifold.
Floating point (mpmath, 30 digits); not part of a proof."""
from mpmath import mp, mpf, pi, sqrt, gamma, besseljzero, besselj, quad, exp, sin, cos, tan, findroot, log, tanh, sinh, diff, nstr, floor, ceil
import itertools, random
mp.dps=30; random.seed(7)
om=lambda n: pi**(mpf(n)/2)/gamma(mpf(n)/2+1)
jz=lambda n: pi if n==1 else besseljzero(mpf(n)/2,1)
ms=lambda n: jz(n)*om(n)**(mpf(1)/n)
def up(x,d): return nstr(ceil(x*10**d)/mpf(10)**d,d+3)
def dn(x,d): return nstr(floor(x*10**d)/mpf(10)**d,d+3)
print('1. constants')
for n in (1,2,3,6,7,8,24): print('  m*_%d ='%n, nstr(ms(n),14))
M=ms(7); j=jz(7); w=om(7)
print('  j =',nstr(j,14),' omega_7 =',nstr(w,14),' 16 pi^3/105 =',nstr(16*pi**3/105,14))
for g in (2,3,5,12,24,48,120): print('  ADE |Gamma| = %3d: m <='%g, up(M*mpf(g)**(-mpf(1)/7),4))
print('  Levenshtein, n = 7:',nstr(j**7/(4**7*gamma(mpf(9)/2)**2),8),'  T^4/+-1: 2 pi =',nstr(2*pi,6),' bound',up(ms(4)*2**(-mpf(1)/4),4))
print('  Cohn-Elkies 0.06933:',nstr(4*pi*mpf('0.06933')**(mpf(1)/7),8),'  0.069335:',nstr(4*pi*mpf('0.069335')**(mpf(1)/7),8),'  LP density 0.327456:',nstr(4*pi*(mpf('0.327456')/w)**(mpf(1)/7),8))
print('  E7 torus 2 pi 2^(3/7) =',nstr(2*pi*2**(mpf(3)/7),10),'  /pi =',nstr(2*2**(mpf(3)/7),8),'  m*/pi =',nstr(M/pi,8))
V=2*pi**(4)/gamma(4); eq=2*pi**(mpf(7)/2)/gamma(mpf(7)/2)
print('  S^7: V =',nstr(V,8),' m =',nstr(sqrt(7)*V**(mpf(1)/7),7),' |S^6|/V^(6/7) =',nstr(eq/V**(mpf(6)/7),7),' pi x =',nstr(pi*eq/V**(mpf(6)/7),8),' 2 pi x =',nstr(2*pi*eq/V**(mpf(6)/7),8))
print('  RP^7:',nstr(4*(V/2)**(mpf(1)/7),8),'  S^7/(Z5:Z8):',nstr(sqrt(40)*(V/40)**(mpf(1)/7),8),' = sqrt40 (pi^4/120)^(1/7):',nstr(sqrt(40)*(pi**4/120)**(mpf(1)/7),8))
print('  Berger:',nstr(4*(16*pi**4/(3*mpf(5)**(mpf(3)/2)))**(mpf(1)/7),8),'  (S3xS3xR)/G:',nstr(sqrt(48)*(pi**4/16*2*pi/sqrt(216))**(mpf(1)/7),8))
print('  S^3/2I:',nstr(sqrt(168)*(2*pi**2/120)**(mpf(1)/3),8),'  A3 torus: 2 pi 2^(1/6) =',nstr(2*pi*2**(mpf(1)/6),8),'  2 pi sqrt168 =',nstr(2*pi*sqrt(168),8))
P3=(sqrt(168)*(2*pi**2/120)**(mpf(1)/3)); D4=2*pi*2**(mpf(1)/4)
print('  S^3/2I x D4 torus:',nstr((P3**3*D4**4)**(mpf(1)/7),8))
print('  products:',[(a,7-a,up((ms(a)**a*ms(7-a)**(7-a))**(mpf(1)/7),4)) for a in (1,2,3)])
print('  hypersurface bound on M_eps: 2 pi w6/w7^(6/7) =',nstr(2*pi*om(6)/w**(mpf(6)/7),8))
print('  densities: 16/27',up(M*(mpf(16)/27)**(mpf(1)/7),4),' 15/32',up(M*(mpf(15)/32)**(mpf(1)/7),4),' 5/8',up(M*(mpf(5)/8)**(mpf(1)/7),4),' S3xS3',nstr(10*pi/(27*sqrt(3)),8),up(M*(10*pi/(27*sqrt(3)))**(mpf(1)/7),4),' 0.5929',up(M*mpf('0.5929')**(mpf(1)/7),4),' 0.5752',up(M*mpf('0.5752')**(mpf(1)/7),4))
print('  2 pi 3^(-1/14) =',nstr(2*pi*3**(-mpf(1)/14),10),'  m* sqrt(1-6e-8) =',nstr(M*sqrt(1-mpf('6e-8')),13),'  Prop R, kappa = 0.1: m <=',nstr(M*sqrt(1-mpf('1e-3')/mpf('7.2')),9))
D0=2*besseljzero(mpf(5)/2,1)/(j*sqrt(mpf('0.99'))); print('  D_0 =',nstr(D0,12),'  1/(72(D0^7-1)) =',nstr(1/(72*(D0**7-1)),8),' with 1.657857:',nstr(1/(72*(mpf('1.657857')**7-1)),8))
g0=mpf(3)/2*19/sqrt(420)+mpf(3)/2*sqrt(mpf(5)/3); print('  g_0 =',nstr(g0,10),'  10/g_0 =',nstr(10/g0,8))
GN=1/mpf('1.22089e19')**2; print('  mass: %s GeV'%nstr(M*mpf(5)**(-mpf(1)/7)*(32*pi**2*GN*mpf('2e16')**9/(mpf(1)/25*8)**3)**(mpf(1)/7),4))

print('2. Section 6: F, a, Lemma 6.3, kernel identity, Case B')
nrm=gamma(mpf(9)/2)*2**(mpf(7)/2)      # J_{5/2}(x)/x^{5/2} -> 1/(2^{5/2} Gamma(7/2))
c0=2**(mpf(5)/2)*gamma(mpf(7)/2)
F=lambda r: mpf(1) if r==0 else c0*besselj(mpf(5)/2,j*r)/(j*r)**(mpf(5)/2)
dF=lambda r: -c0*j*besselj(mpf(7)/2,j*r)/(j*r)**(mpf(5)/2)
a=-F(1); G=lambda s: -s**6*dF(s)/j**2
print('  a =',nstr(a,12),'  int_0^1 F^2 r^6 - a^2/2 =',nstr(quad(lambda r:F(r)**2*r**6,[0,.25,.5,.75,1])-a**2/2,3),'  G(0.6) - int =',nstr(G(mpf('.6'))-quad(lambda r:F(r)*r**6,[0,.3,.6]),3))
mn=mpf(10); mR=mpf(10); k0=j**2/49
for i in range(1,400):
    x=mpf(i)/400; s=(1-x)**(mpf(1)/7); y=(F(s)+a)/a; Y=x-7*G(s)/a
    mn=min(mn,(2*y*(x-Y)+Y-x**3)/x**3)
    if y<=.5:
        z=k0*(x*x/2+4*x**3/7); assert y>=1-exp(-z) and z<=log(2) and x<=.85 and z-z*z/2>=.65*z and mpf('.65')*z>=mpf('.32')*x*x and Y>=.1*x**3
        mR=min(mR,k0-1+8*k0*x/7-k0**2*x*x*(mpf(1)/2+4*x/7)**2+(1-z)**2/10)
print('  Lemma 6.3: min of (left side - x^3)/x^3 =',nstr(mn,5),'  min of the last expression in the proof =',nstr(mR,5))
t=mpf('.9'); print('  kernel identity, max error:',nstr(max(abs(quad(lambda s:(u-u**6/s**5)/5*(6*t**3/s**2+6*s),[u,t])+3*t**2*(u-u**6/t**5)/5-(t**3-u**3)) for u in (mpf('.1'),mpf('.4'),mpf('.8'))),3))
L=mpf('.7')/sqrt(6); J0=exp(-mpf('.1084')**2*mpf('1.3')**4/20); b0=(mpf(9)/2/J0)**(mpf(1)/7); x=sqrt(L)*b0; r1=sinh(x)/x*b0/sqrt(2)
print('  Case B: conjugate radius',nstr(pi/sqrt(L),6),' J_0 =',nstr(J0,8),' b_0 =',nstr(b0,8),' rho_1 =',nstr(r1,8),' pi/(2 sqrt Lambda) =',nstr(pi/2/sqrt(L),6))

print('3. Section 5.3: the law of three points, n = 3')
K=lambda s,t,r: mpf(0) if r<abs(s-t) or r>s+t else ((1/(6*s*t*r)) if s+t+r<2 else exp(s+t+r-2)/(3*s*t*r))
be=[findroot(lambda b: sin(b)-b*cos(b),x0) for x0 in (4.4934,7.7253,10.904)]
Fk=lambda b,r: sin(b*r)/(b*r)
e1=e2=e3=e4=mpf(0)
for _ in range(12):
    s,t=mpf(random.uniform(.05,1)),mpf(random.uniform(.05,1)); pts=sorted({mpf(0),abs(s-t),min(s+t,mpf(1)),min(max(2-s-t,abs(s-t)),mpf(1)),mpf(1)})
    e1=max(e1,abs(quad(lambda r:K(s,t,r)*3*r*r,pts)-1))
    for b in be: e2=max(e2,abs(quad(lambda r:Fk(b,r)*K(s,t,r)*3*r*r,pts)-Fk(b,s)*Fk(b,t)))
    if s+t>1:
        cs=(s*s+t*t-(2-s-t)**2)/(2*s*t); mass=quad(lambda r:K(s,t,r)*3*r*r,[2-s-t,1])
        e3=max(e3,abs(mass-(1+cs)/2),abs((cs-1)/2+(1-s)*(1-t)/(s*t)))
for _ in range(40):
    s,t,r=[mpf(random.uniform(.02,.98)) for _ in range(3)]
    if r<abs(s-t)+.01 or r>s+t-.01 or abs(s+t+r-2)<.01: continue
    if s+t+r<2: R0=lambda s,t:s*t*r/2; R1=lambda s,t:r*(s*s+t*t-r*r)/4
    else: R0=lambda s,t:s*t*r*exp(s+t+r-2); R1=lambda s,t:-r*(1-s)*(1-t)*exp(s+t+r-2)
    e4=max(e4,abs(diff(lambda u:R0(u,t),s)+diff(lambda u:R1(s,u),t)-2*R0(s,t)/s))
print('  marginal',nstr(e1,3),'  product formula',nstr(e2,3),'  angle law',nstr(e3,3),'  comparison identity',nstr(e4,3))

print('4. Joyce orbifold of Proposition 7.4')
q=lambda k: mpf(k[0]**2+k[1]**2+3*k[2]**2)/4+sum(v*v for v in k[3:])
al=((-1,-1,-1,-1,1,1,1),(0,)*7); bt=((-1,-1,1,1,-1,-1,1),(0,.5,0,0,0,0,0)); ga=((-1,1,-1,1,-1,1,-1),(.5,0,.5,0,0,0,0))
mul=lambda g,h:(tuple(x*y for x,y in zip(g[0],h[0])),tuple((x*u+v)%1 for x,u,v in zip(g[0],h[1],g[1])))
G8={((1,)*7,(0,)*7)}
for g in (al,bt,ga): G8|={mul(g,h) for h in list(G8)}
def survives(k):   # is the average of e(k.x) over the group non-zero?
    d={}
    for s,tt in G8:
        kk=tuple(x*y for x,y in zip(s,k)); d[kk]=d.get(kk,0)+(-1)**int(round(2*sum(x*y for x,y in zip(k,tt))))
    return any(d.values())
low=[k for k in itertools.product((-2,-1,0,1,2),repeat=7) if any(k) and q(k)<=1]
print('  order',len(G8),'  smallest q(k) that survives:',nstr(min(q(k) for k in low if survives(k)),4),'  modes with q < 1:',sorted({tuple(abs(v) for v in k[:3]) for k in low if q(k)<1}))
