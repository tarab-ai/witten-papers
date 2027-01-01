# How the function of Theorem 3.6 was found (linear programming, n=7), with a proof of the signs by Bernstein coefficients. Usage: flat7_search.py OUTPUTFILE
# f(x)=p(t)e^{-t/2}, fhat=q(t)e^{-t/2}, t=2 pi |x|^2, p=sum c_k L_k^{5/2}, q=sum (-1)^k c_k L_k^{5/2}
import numpy as np, sympy as sp, sys
from fractions import Fraction
from scipy.optimize import linprog
from scipy.special import eval_genlaguerre, gammaln
al=2.5; n=7
def lagfun(d,t):      # normalised Laguerre functions, k=0..d, times e^{-t/2}; recurrence
    A=np.zeros((d+1,len(t))); w=np.exp(-t/2)
    A[0]=1; 
    if d: A[1]=1+al-t
    for k in range(1,d): A[k+1]=((2*k+1+al-t)*A[k]-(k+al)*A[k-1])/(k+1)
    nk=np.exp(.5*(gammaln(np.arange(d+1)+al+1)-gammaln(np.arange(d+1)+1)))
    return A/nk[:,None],nk
def solve(d,tr,rounds=12,marg=1e-9):
    tmax=6*d+40; gf=np.linspace(tr,tmax,40*d); gh=np.linspace(0,tmax,40*d)
    sg=(-1.)**np.arange(d+1)
    def scale(A): return A/np.maximum(np.abs(A).max(0),1e-300)
    A0,nk=lagfun(d,np.array([0.])); a0=A0[:,0]
    for it in range(rounds):
        P=scale(lagfun(d,gf)[0]); Q=scale(lagfun(d,gh)[0]*sg[:,None])
        A_ub=np.vstack([P.T,-Q.T]); b=np.concatenate([np.full(len(gf),-marg),np.full(len(gh),-marg)])
        r=linprog(-(a0*sg),A_ub=A_ub,b_ub=b,A_eq=a0[None],b_eq=[1],bounds=(None,None),method='highs',options=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
        if r.status: return None
        c=r.x
        # refine near violations
        T=np.linspace(0,tmax,4000*d); L=scale(lagfun(d,T)[0]); vp=c@L; vq=(c*sg)@L
        lm=lambda v: np.r_[False,(v[1:-1]>=v[:-2])&(v[1:-1]>=v[2:]),False]; bad1=T[(T>=tr)&(vp>-marg/2)&lm(vp)]; bad2=T[(vq<marg/2)&lm(-vq)]
        if len(bad1)+len(bad2)==0: break
        gf=np.unique(np.concatenate([gf,bad1])); gh=np.unique(np.concatenate([gh,bad2]))
    return c,nk,a0,sg

from math import comb
from mpmath import mp,mpf,pi,sqrt,nstr
import time
mp.dps=30
def lag_exact(d):     # coefficients (Fractions) of L_k^{5/2} in powers of t
    L=[[Fraction(1)],[Fraction(7,2),Fraction(-1)]]
    for k in range(1,d):
        a=[Fraction(0)]*(k+2)
        for i,v in enumerate(L[k]): a[i]+=(2*k+1+Fraction(5,2))*v; a[i+1]-=v
        for i,v in enumerate(L[k-1]): a[i]-=(k+Fraction(5,2))*v
        L.append([v/(k+1) for v in a])
    return L
def shift(p,a):       # p(a+u)
    p=p[:]; n=len(p)
    for i in range(n):
        for j in range(n-2,i-1,-1): p[j]+=a*p[j+1]
    return p
def positive_on(p,a,b,depth=0):      # exact proof of p>0 on [a,b] by Bernstein coefficients and bisection
    n=len(p)-1; q=shift(p,a); h=b-a; q=[c*h**i for i,c in enumerate(q)]
    B=[sum(Fraction(comb(k,i),comb(n,i))*q[i] for i in range(k+1)) for k in range(n+1)]
    if all(v>0 for v in B): return True
    if B[0]<=0 or B[-1]<=0 or depth>26: return False
    m=(a+b)/2; return positive_on(p,a,m,depth+1) and positive_on(p,m,b,depth+1)
def positive_beyond(p,a):            # p>0 on [a,infinity)
    q=shift(p,a); return q[-1]>0 and all(v>=0 for v in q) and q[0]>0
def certify(p,a,top=Fraction(400)): 
    t=time.time(); r1=positive_beyond(p,top); r2=r1 and positive_on(p,a,top); return r2
for d,tr,marg in ((27,11.880521668172353,1e-8),(27,11.880521668172353,1e-7),(27,11.880521668172353,3e-7),(23,11.880521668172353,1e-7)): # odd degree: leading signs of f and fhat must differ
    t0=time.time(); s=solve(d,tr,rounds=25,marg=marg)
    if s is None: print("LP failed"); continue
    c,nk,a0,sg=s; cr=[Fraction(float(v)).limit_denominator(10**24) for v in c/nk]; L=lag_exact(d)
    p=[sum((cr[k]*L[k][i] for k in range(i,d+1)),Fraction(0)) for i in range(d+1)]; q=[sum((cr[k]*(-1)**k*L[k][i] for k in range(i,d+1)),Fraction(0)) for i in range(d+1)]
    tq=Fraction(tr*(1+2e-6)).limit_denominator(10**8); t1=time.time()
    ok1=certify([-v for v in p],tq); ok2=certify(q,Fraction(0))
    m=2*pi*sqrt(mpf(tq.numerator)/tq.denominator/(2*pi))*((mpf(p[0].numerator)/p[0].denominator)/(mpf(q[0].numerator)/q[0].denominator))**(mpf(1)/7)
    print("degree",d,"margin",marg,"LP time %.0f s, check %.0f s"%(t1-t0,time.time()-t1)," f<0 beyond t_r proved:",ok1," fhat>0 proved:",ok2,"  m <=",nstr(m,12)," centre density",nstr((m/(4*pi))**7,9)); sys.stdout.flush()
    if ok1 and ok2: open(sys.argv[1],'w').write("f(x)=e^{-t/2} sum c_k L_k^{5/2}(t), t=2 pi |x|^2, t_r = %s\nc = %s\nm <= %s\n"%(tq,[str(v) for v in cr],nstr(m,15))); break
