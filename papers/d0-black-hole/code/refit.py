# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, simulation side.
# Published continuum large-N energies: MCSMC arXiv:1606.04951 Table 1 (mu=0); arXiv:2210.04881 Tables 2,3,4 (mu=0.5). Correction to mu=0: -0.0076 at T=0.3 as in Table 5 there; at the
# other two T the mu^2 term of arXiv:2612.25096, (E.16), 0.01826 T^(4/5), plus a term c T^(-6/5) with c from the value at T=0.3.
# Question: do the DATA exclude a1=-12.375, or only the two-term fits?
import numpy as np
from scipy.stats import chi2 as X
a0=7.4070; g=-12.375
A=[(.4,.38,.06),(.5,.74,.02),(.6,1.15,.02),(.7,1.54,.03),(.8,1.99,.03),(.9,2.57,.04),(1.,3.11,.04)]
low=[(.25,.157-.0068,.056),(.3,.232-.0076,.01),(.35,.318-.0084,.019)]
P={'a1':23/5,'a2':29/5,'a3':32/5,'a4':7.0}
def fit(d,free,fixed={}):
    T,y,s=map(np.array,zip(*d)); r=y-a0*T**2.8-sum(v*T**P[k] for k,v in fixed.items())
    M=np.array([T**P[k]/s for k in free]).T; C=np.linalg.inv(M.T@M); b=C@M.T@(r/s); c=((r/s-M@b)**2).sum(); n=len(d)-len(free)
    return dict(zip(free,zip(b,np.sqrt(np.diag(C))))),c,n,X.sf(c,n)
def show(t,r): print(f'{t:62s}',' '.join(f'{k}={v[0]:8.2f}+-{v[1]:5.2f}' for k,v in r[0].items()),f' chi2={r[1]:6.2f}/{r[2]} p={r[3]:.3f}')
for nm,d in (('2016, T<=0.9',A[:6]),('2016+2022, T<=0.9',low+A[:6]),('2016+2022, T<=0.7',low+A[:4])):
    print('#',nm)
    show('a1,a2 free (the published kind of fit)',fit(d,['a1','a2']))
    show('a1=gravity, a2 free',fit(d,['a2'],{'a1':g}))
    show('a1,a2,a3 free',fit(d,['a1','a2','a3']))
    show('a1=gravity, a2,a3 free',fit(d,['a2','a3'],{'a1':g}))
    show('a1=-9.90, a2,a3 free',fit(d,['a2','a3'],{'a1':-9.90}))
print('# what would decide: difference of energies between the two fits, and error needed for 5 sigma')
d=low+A[:6]; f1=fit(d,['a1','a2'])[0]; f2=fit(d,['a2','a3'],{'a1':g})[0]
for T in (.1,.15,.2,.25,.3,.4):
    e1=a0*T**2.8+sum(v[0]*T**P[k] for k,v in f1.items()); e2=a0*T**2.8+g*T**4.6+sum(v[0]*T**P[k] for k,v in f2.items())
    print(f'T={T}: two-term fit {e1:.5f}  gravity {e2:.5f}  difference {e1-e2:.5f}  = {100*(e1-e2)/e2:.2f} %  leading only {a0*T**2.8:.5f}')
