# Proposition 7.3: explicit gap for EVERY closed Einstein Z^6, Ric = 5, not locally round (all nearly Kaehler links included): vol(Z) <= (1-d) vol(S^6)
# Setting: C(Z) Ricci-flat, rho = distance to the vertex, |Rm| = kappa(z)/rho^2, K = max kappa at p = (1,z0), w = K^2 rho^-4 - |Rm|^2 >= 0, w(p)=0.
#  Lap rho^-4 = -4 rho^-6.  |grad Rm|^2 >= 8|Rm|^2/rho^2 (radial derivative -2Rm/rho gives 4; each of the four slots = d_rho gives 1).
#  At p: 0 <= Lap w <= -4K^2 + 2 g0 K^3 - 16 K^2, so K >= 10/g0.
#  On B(p,s), s<1: int G_s |grad Rm|^2 <= (g0 K^3 - 2K^2)(1-s)^-6 int G_s.  Then Step 3 with that constant, r<1.
# Units x = t sqrt K:  D >= (1-z) int x(1-x/R)(A x - B(x) x^2 - C/(x(1-x/R)))_+^2 dx,  B(x) = (1/4) sqrt(3/20) sqrt((g0-2/K)/(1-z)) (1-x/sqrt K)^-3
from mpmath import iv, mp, mpf
iv.dps=25; mp.dps=25
Q=lambda p,q=1: iv.mpf(p)/iv.mpf(q); lo=lambda x: mpf(x.a); hi=lambda x: mpf(x.b); sq=iv.sqrt
g0=Q(3,2)*19/sq(Q(420))+3*sq(Q(5,3))/2
def rhs(d,Rr,z,Ka,Kb,M=1500):      # valid for all K in [Ka,Kb]: g0-2/Kb and (1-x/sqrt Ka)^-3 are the worst values. Kb=None: infinity
    A=sq(Q(1,42)-d/(5*z))/3; g=g0-(2/Kb if Kb is not None else 0); B0=sq(Q(3,20))*sq(g/(1-z))/4; C=sq(-iv.log(1-z)*d/(1-z)); s=sq(Ka)
    h=lo(Rr)/M; tot=iv.mpf(0)
    for i in range(1,M-1):
        u=iv.mpf(h*i); w=iv.mpf(h*(i+1)); e=min(lo(u*(1-u/Rr)),lo(w*(1-w/Rr)))
        if e<=0: break
        v=lo(A*u-B0*(1-w/s)**-3*w*w)-hi(C/iv.mpf(e))           # crude but valid on the box
        if v>0: tot+=iv.mpf(e)*iv.mpf(v)**2*(w-u)
    return lo((1-z)*tot)
K0=10/g0; print('K >= 10/g0 =',K0)
def ok(Ka,Kb,d,Rl,z=Q(5,10000)):
    for f in Rl:
        Rr=iv.mpf(f)
        if hi(Rr/sq(Ka))>=1: continue
        if rhs(Q(*d),Rr,z,Ka,Kb)>hi(Q(*d)): return f
    return None
import sys
for d in ((100,10**9),(105,10**9),(110,10**9),(115,10**9)):
    K=iv.mpf(lo(K0)); good=True; used=[]
    while lo(K)<400:
        Kb=iv.mpf(lo(K)*mpf('1.04')); f=ok(K,Kb,d,('0.8','0.75','0.7','0.65','0.85','0.9'))
        if f is None: good=False; break
        used.append(f); K=Kb
    if good: f=ok(K,None,d,('0.8','1.0','1.5')); good=f is not None
    print('d =',d[0]/d[1],' proved for all K >= 10/g0:',good,'' if good else ' (fails near K = %s)'%mp.nstr(lo(K),5),' radii used:',sorted(set(used)))
    if not good: break
