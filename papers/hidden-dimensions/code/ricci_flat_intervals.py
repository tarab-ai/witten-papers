# Section 6: every numerical step in the proof of Theorem 6.1, with outward-rounded interval arithmetic (mpmath.iv).
# Closed forms (half-integer Bessel functions): with x = j s,
#   F = 15 j2(x)/x^2,  G = 15 s^7 j3(x)/x^3,  j2 = (3/x^3-1/x) sin x - 3 cos x/x^2,  j3 = (15/x^4-6/x^2) sin x - (15/x^3-1/x) cos x
from mpmath import iv, mp, mpf
iv.dps=40; mp.dps=40
Q=lambda p,q=1: iv.mpf(p)/iv.mpf(q)
lo=lambda x: mpf(x.a); hi=lambda x: mpf(x.b)
# --- j = first positive zero of f(x) = (15-6x^2) sin x - (15x-x^3) cos x; uniqueness in (0,7.7) follows from f' = x^6 F_7/15 (see lemma_6_3_intervals.py)
f=lambda x: (15-6*x*x)*iv.sin(x)-(15*x-x**3)*iv.cos(x)
a0,b0=mpf('6.9879320005005'),mpf('6.9879320005255')
sa,sb=f(iv.mpf(a0)),f(iv.mpf(b0)); assert (lo(sa)>0 and hi(sb)<0) or (hi(sa)<0 and lo(sb)>0)
for _ in range(100):
    m=(a0+b0)/2; fm=f(iv.mpf(m))
    if (lo(fm)>0)==(lo(sa)>0) and (lo(fm)>0 or hi(fm)<0): a0=m
    elif lo(fm)>0 or hi(fm)<0: b0=m
    else: break
j=iv.mpf([a0,b0]); print('j in',j)
def F(s): x=j*s; return 15*((3/x**3-1/x)*iv.sin(x)-3*iv.cos(x)/x**2)/x**2
def g(s): x=j*s; return 15*((15/x**4-6/x**2)*iv.sin(x)-(15/x**3-1/x)*iv.cos(x))/x**3      # G/s^7
a=-F(Q(1)); print('a in',a)
c99=Q(99,100)
# H = (2/(a^2(1+0.02/7))) * Phi,  Phi = G(F+0.01a) + 0.99 a^2 (1-s^7)/7   [algebra: (F+a)G+0.99a|E|, |E| = a(1-s^7)/7 - G]
nrm=2/(a*a*(1+Q(2,700)))
Phi=lambda s: s**7*g(s)*(F(s)+a/100)+c99*a*a*(1-s**7)/7
H=lambda s: nrm*Phi(s)
H0=2*c99/(7*(1+Q(2,700))); print('H(0) =',H0)
# (N1) H >= H(0) on [0,s1]  <=>  (G/s^7)(F+0.01a) >= 0.99a^2/7.  G/s^7 is 1/7 of the mean of F over B_s, so it decreases; F decreases.
#      Both factors are positive at s1, so the product decreases on [0,s1]: ONE evaluation at s1 is a proof.
s1=Q(799,1000); d=g(s1)*(F(s1)+a/100)-c99*a*a/7; print('(N1) at 0.799: F+0.01a =',F(s1)+a/100,' difference =',d); assert lo(d)>0 and lo(F(s1)+a/100)>0
# (N2) Phi' = s^6 (F+a)(F-0.99a) + G F',  G F' <= 0, F+a >= 0, F decreasing. So Phi' < 0 wherever F < 0.99 a: ONE evaluation at 0.79.
d2=F(Q(79,100))-c99*a; print('(N2) F(0.79)-0.99a =',d2); 
if hi(d2)>=0:
    # else use G F' = -j^-2 ... on the short remaining interval
    pass
assert hi(d2)<0
# --- Case A: D >= rhs(D,rho) forces D >= d if rhs(d,rho) > d (rhs decreases in D). Lower sums over boxes.
sq=iv.sqrt; g0=Q(3,2)*19/sq(Q(420))+3*sq(Q(5,3))/2; print('g0 =',g0)
def rhs(d,rho,z,M):
    A=sq(Q(1,42)-d/(5*z))/3; B=sq(Q(3,20))*sq(g0/(1-z))/4; C=sq(-iv.log(1-z)*d/(1-z))
    # boxes [i h,(i+1) h] up to min(rho, A/B); lower bound of x(1-x/rho)(Ax-Bx^2-C/(x(1-x/rho)))_+^2
    top=min(lo(rho),lo(A/B)); h=top/M; tot=iv.mpf(0)
    for i in range(1,M):
        u=iv.mpf(h*i); w=iv.mpf(h*(i+1)); 
        if hi(w)>=lo(rho): break
        # x(1-x/rho) is concave: min over the box at an end; Ax-Bx^2 concave: min at an end
        e1=u*(1-u/rho); e2=w*(1-w/rho); e=min(lo(e1),lo(e2)); v=min(lo(A*u-B*u*u),lo(A*w-B*w*w))-hi(C/iv.mpf(e))
        if v>0: tot+=iv.mpf(e)*iv.mpf(v)**2*(w-u)
    return lo((1-z)*tot)
z=Q(5,10000); K1=Q(7,10); sK=sq(K1)
def dval(rho,dtry,M=6000):
    r=rhs(Q(*dtry),rho,z,M); return r, r>hi(Q(*dtry))
for nm,rho,dt in (('d*(0.795 sqrt K1) >= 2.200e-7',Q(795,1000)*sK,(2200,10**10)),('d*(0.6 sqrt K1) >= 1.956e-7',Q(6,10)*sK,(1956,10**10)),('d*(infinity) >= 2.94e-7 (rho = 10^4)',Q(10**4),(2940,10**10)),('d*(0.3) >= 1.25e-7',Q(3,10),(1250,10**10))):
    r,ok=dval(rho,dt); print('(N3)',nm,': rhs(d) =',mp.nstr(r,8),' proved:',ok)
print('   eta_A >= H(0)*2.2e-7 =',lo(H0*Q(2200,10**10)),';  kappa_A >= (1-0.6^7)*1.956e-7 =',lo((1-Q(6,10)**7)*Q(1956,10**10)))
# --- Case B
Lam=K1/sq(Q(6)); sL=sq(Lam); b=Q(13,10)
# |S|<=c1 t for t<=1.3 as soon as K1/(3 sqrt5)+c1^2 1.69/5 < c1 (continuity in t)
c1=Q(1084,10000); chk=K1/(3*sq(Q(5)))+c1**2*b**2/5; print('c1 test: ',chk,'<',c1); assert hi(chk)<lo(c1)
J=iv.exp(-c1**2*b**4/20); R7=Q(9,2)/J; R_=iv.exp(iv.log(R7)/7); x=sL*R_; sig=(iv.exp(x)-iv.exp(-x))/(2*x); r1=sig*R_/sq(Q(2)); print('J >=',lo(J),' sqrt2 q <=',hi(R_),' rho_1 <=',hi(r1)); assert hi(R_)<1.3
r1=iv.mpf(hi(r1)); th=lambda y: (iv.exp(2*y)-1)/(iv.exp(2*y)+1)
def cap(s):   # normalised area: 1/2 - (15/16)(c - 2c^3/3 + c^5/5), c = cos(angle); increasing in s
    c=th(sL*r1)/th(sL*s); return Q(1,2)-Q(15,16)*(c-2*c**3/3+c**5/5)
N=400; S=[r1+(1-r1)*Q(i,N) for i in range(N+1)]; S[N]=Q(1); Hs=[H(s) for s in S]; Hs[N]=iv.mpf(0); cp=[iv.mpf(0)]+[cap(s) for s in S[1:]]
tot=mpf(0); kap=mpf(0)
for i in range(1,N):
    dH=lo(Hs[i]-Hs[i+1]); tot+=max(dH,0)*max(lo(cp[i]),0); kap+=lo(S[i+1]**7-S[i]**7)*max(lo(cp[i]),0)
print('(N4) Case B: eta_B >=',mp.nstr(tot,8),'  kappa_B >=',mp.nstr(kap,8),'  H(rho_1) =',Hs[0],'< H(0)')
X0=Q(1,100); print('eta_R =',X0**3/(7+2*X0))
om=16*iv.pi**3/105; ms=j*iv.exp(iv.log(om)/7); print('m* =',ms); print('m* sqrt(1-6e-8) =',ms*sq(1-Q(6,10**8)),'  m*-that =',ms*(1-sq(1-Q(6,10**8)))); print('m* sqrt(1-6.2e-8) =',ms*sq(1-Q(62,10**9)))
for nm,t in (('1/2',Q(1,2)),('16/27',Q(16,27)),('15/32',Q(15,32)),('5/8',Q(5,8))): print('m*.(%s)^(1/7) ='%nm,ms*iv.exp(iv.log(t)/7))
print('2 pi 3^(-1/14) =',2*iv.pi*iv.exp(-iv.log(Q(3))/14))
