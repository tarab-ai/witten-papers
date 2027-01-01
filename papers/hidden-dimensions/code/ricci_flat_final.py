# Final constants at K1 = 0.7, zeta = 0.0005, with finer grids; and the volume-diameter constant kappa_0
from mpmath import *
mp.dps=25
exec(open(__file__.replace('ricci_flat_final.py','ricci_flat_constants.py')).read().split('# ---- Case A')[0].split("print('j, a")[0])
def setup(g0,z,M=4000):
    z=mpf(z)
    def rhs(d,rho):
        A=sqrt(mpf(1)/42-d/z/5)/3; B=sqrt(mpf(3)/20)*sqrt(g0/(1-z))/4; C=sqrt(-log(1-z)*d/(1-z)); up=min(rho,A/B); h=up/M; tot=mpf(0); prev=mpf(0)
        for i in range(1,M+1):            # lower bound: min of the end values on each cell of x v(x)^2 (1-x/rho) (piecewise monotone; error O(h) downwards)
            x=h*i; w=mpf(0)
            if x<rho:
                v=A*x-B*x*x-C/(x*(1-x/rho))
                if v>0: w=x*(1-x/rho)*v*v
            tot+=min(prev,w); prev=w
        return (1-z)*tot*h
    def dstar(rho):
        lo,hi=mpf(0),mpf('2e-5')
        for _ in range(26):
            m=(lo+hi)/2
            if m/z>mpf(5)/42 or rhs(m,rho)<m: hi=m
            else: lo=m
        return lo
    return dstar
gp=mpf(3)/2*19/sqrt(mpf(420))+3*sqrt(mpf(5)/3)/2; K1=mpf('0.7'); sK=sqrt(K1)
# monotonicity of H: grid check of H' < 0 on [0.79,1) and H > H(0) on (0,0.79]
N=4000; V=[H(mpf(i)/N) for i in range(N+1)]
print('H(0) =',nstr(V[0],8),' H>=H(0) on (0,.799]:',all(V[i]>=V[0] for i in range(1,int(.799*N))),' H decreasing on [.79,1]:',all(V[i+1]<=V[i] for i in range(int(.79*N),N)))
for name,g0,z in(('proved constant c0/2=3.3272',gp,'0.0005'),('computed sup c0/2=sqrt(3/2)',sqrt(mpf(3)/2),'0.002')):
    ds=setup(g0,z); r=mpf('0.795'); d=ds(r*sK); eta=V[0]*d; r2=mpf('0.6')
    print(name,': d*(.795 sqrt K1) =',nstr(d,6),' eta_A =',nstr(eta,6),' m <= m* -',nstr(ms*(1-sqrt(1-eta)),5),'; d*(infinity) =',nstr(ds(mpf(10)**6),6),'; kappa_A = (1-r^7)d* at r=.6:',nstr((1-r2**7)*ds(r2*sK),5))
# Case B
Lam=K1/sqrt(6); sL=sqrt(Lam); c1=K1/(3*sqrt(5))
for _ in range(60): c1=K1/(3*sqrt(5))+c1**2*mpf('1.3')**2/5
J=exp(-c1**2*mpf('1.3')**4/20); q=((mpf(9)/2)/2**3.5/J)**(mpf(1)/7); sig=sinh(sL*sqrt(2)*q)/(sL*sqrt(2)*q); r1=sig*q
cap=lambda s: quad(lambda x: sin(x)**5,[0,acos(tanh(sL*r1)/tanh(sL*s))])/(mpf(16)/15)
L=[r1+(1-r1)*i/200 for i in range(201)]; cp=[mpf(0)]+[cap(x) for x in L[1:]]
print('Case B: Lambda, sqrt2 q, rho_1 =',nstr(Lam,6),nstr(sqrt(2)*q,6),nstr(r1,7),' eta_B >=',nstr(sum((H(L[i])-H(L[i+1]))*cp[i] for i in range(200)),6),' kappa_B >=',nstr(sum((L[i+1]**7-L[i]**7)*cp[i] for i in range(200)),6))
print('two caps disjoint not needed (one cap used). conj. radius pi/sqrt(Lam) =',nstr(pi/sL,5))
print('eta_R (X0=.01) =',nstr(etaR,6),' m* =',nstr(ms,12),' m* sqrt(1-6e-8) =',nstr(ms*sqrt(1-mpf('6e-8')),12))
