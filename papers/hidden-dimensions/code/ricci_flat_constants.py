# Explicit constants for the Ricci-flat theorem, n = 7 (volume scale V = omega_7, R_V = 1)
from mpmath import *
mp.dps=30
n=7; om=pi**3.5/gamma(mpf(9)/2); j=findroot(lambda x: besselj(3.5,x),6.988); ms=j*om**(mpf(1)/7)
c=gamma(mpf(7)/2)*2**2.5
F=lambda s: c*besselj(2.5,j*s)/(j*s)**2.5 if s>0 else mpf(1)
a=-F(1)
G=lambda s: c*besselj(3.5,j*s)*s**7/(j*s)**3.5 if s>0 else mpf(0)   # int_0^s F r^6 dr
X0=mpf('0.01'); etaR=X0**3/(7+2*X0)                       # Proposition 6.5
absE=lambda s: a*(1-s**7)/7-G(s)
H=lambda s: 2*((F(s)+a)*G(s)+a*absE(s)*(1-X0))/(a**2*(1+2*X0/7))
print('j, a, m* =',nstr(j,10),nstr(a,8),nstr(ms,12)); print('check G(1)=0:',nstr(G(mpf(1)),3),' H(0)=',nstr(H(mpf(0)),8))
N=2000; S=[mpf(i)/N for i in range(N+1)]; Hv=[H(s) for s in S]
Hm=[Hv[0]]
for h in Hv[1:]: Hm.append(min(Hm[-1],h))
print('H decreasing below H(0) from s =',next(float(S[i]) for i in range(1,N+1) if Hv[i]<Hv[0]), ' min of H on [0,.7]:',nstr(min(Hv[:1401]),8))
# ---- Case A: deficit forced by curvature at the maximum of |Rm| (units K = 1, rho = r sqrt K)
g0=mpf(3)/2*19/sqrt(mpf(420))+3*sqrt(mpf(5)/3)/2          # c0/2 = 3.3271
def rhs(d,rho,z):
    A=sqrt(mpf(1)/42-d/z/5)/3; B=sqrt(mpf(3)/20)*sqrt(g0/(1-z))/4; C=sqrt(-log(1-z)*d/(1-z))
    M=400; up=min(rho,A/B); t=lambda i: up*(i+mpf(1)/2)/M; tot=mpf(0)
    for i in range(M):
        x=t(i); v=A*x-B*x*x-C/(x*(1-x/rho)) if x<rho else -1
        if v>0: tot+=x*(1-x/rho)*v*v
    return (1-z)*tot*up/M
def dstar(rho,z=mpf('0.002')):
    lo,hi=mpf(0),mpf('1e-5')
    for _ in range(40):
        m=(lo+hi)/2
        if m/z>mpf(5)/42 or rhs(m,rho,z)<m: hi=m
        else: lo=m
    return lo
print('zeta scan at rho=10:',[(z,nstr(dstar(mpf(10),mpf(z)),5)) for z in ('0.0005','0.001','0.002','0.005','0.01')])
z=mpf('0.001')
for rho in ('0.2','0.3','0.4','0.5','0.7','1','2','10','1000'): print('rho',rho,' d* =',nstr(dstar(mpf(rho),z),6))
# ---- Case B: |Rm| <= K1 everywhere: one cap
def caseB(K1):
    Lam=K1/sqrt(6); sL=sqrt(Lam)
    c1=K1/(3*sqrt(5)); 
    for _ in range(50): c1=K1/(3*sqrt(5))+c1**2*mpf('1.3')**2/5    # |S| <= c1 t for t <= 1.3
    J=exp(-c1**2*mpf('1.3')**4/20)
    q=((mpf(9)/2)/2**3.5/J)**(mpf(1)/7); R=sqrt(2)*q
    sig=sinh(sL*R)/(sL*R); rho1=sig*q
    cap=lambda s: quad(lambda x: sin(x)**5,[0,acos(tanh(sL*rho1)/tanh(sL*s))])/(mpf(16)/15) if s>rho1 else mpf(0)
    tot=mpf(0)
    if rho1<1:
        L=[rho1+(1-rho1)*i/60 for i in range(61)]
        for i in range(60): tot+=(H(L[i])-H(L[i+1]))*cap(L[i])   # lower Riemann-Stieltjes sum, cap increasing, H decreasing
    return Lam,J,q,rho1,cap(mpf(1)) if rho1<1 else 0,tot
for K1 in ('0.1','0.25','0.4','0.5','0.6','0.7','0.8','0.9','1.0'):
    K1=mpf(K1); L=caseB(K1); 
    r=mpf('0.75'); best=max((Hm[int(rr*N)]*dstar(mpf(rr)*sqrt(K1),z),rr) for rr in (0.7,0.75,0.8,0.85))
    print('K1',nstr(K1,3),' Lam %s J %s q %s rho1 %s cap(1) %s etaB %s | etaA %s at r=%s'%tuple([nstr(x,6) for x in L]+[nstr(best[0],5),best[1]]))
print('etaR =',nstr(etaR,6))
