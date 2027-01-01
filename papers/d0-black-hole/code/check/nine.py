# Context (true and complete): mathematical physics, black hole of D0-branes; radial integrals with nine curved directions (Section 7.1) from the stored densities,
# with the form of the density in k = |K|: P(k) k^-a (1+k)^-b.
import numpy as np
from scipy.special import roots_jacobi
import os; Z=np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../operator/ten/mom/alpha2_m7_n12.npz')); AL,V,xs=Z['AL'],Z['V'],Z['xs']; m=7
def res(k,f,deg):
    w=1/np.abs(f); s=2*(k-k.min())/(k.max()-k.min())-1; C=np.polynomial.chebyshev.chebvander(s,deg); cf=np.linalg.lstsq(C*w[:,None],f*w,rcond=None)[0]; return np.abs((C@cf-f)*w).max()
for c in (0,1):
    o=[]
    for a in range(0,12):
        for b in range(0,12):
            for d in range(3,13):
                r=max(res(np.sqrt(1-AL*(1-xs[i])),V[:,i,c]*np.sqrt(1-AL*(1-xs[i]))**a*(1+np.sqrt(1-AL*(1-xs[i])))**b,d) for i in (6,7,8))
                if r<1e-8: o.append((d,a,b,float('%.1e'%r))); break
    o.sort(); print('form at fixed x, L%d: (degree,a,b,residual)'%((8,12)[c]),o[:4])
def radial(al,f,a,b,e,nt,lo=2):
    kf=lambda x:np.sqrt(np.abs(1-al*(1-x))) if abs(al)>1e-9 else x
    k=kf(xs); A_,B_=kf(0.),kf(1.); s=lambda k:(2*k-A_-B_)/(B_-A_)
    if al==1: g=lambda x,k:np.sqrt(x)**lo/(1+k)**b
    else: g=lambda x,k:(x**lo/(k**a*(1+k)**b) if abs(al)>1e-9 else x**lo)
    w=1/np.abs(f); M=np.polynomial.chebyshev.chebvander(s(k),nt-1)*g(xs,k)[:,None]; cf=np.linalg.lstsq(M*w[:,None],f*w,rcond=None)[0]
    p=lo if al==1 else 2*lo; t,wt=roots_jacobi(200,0,2*e+1+p); t=(t+1)/2; wt=wt/2**(2*e+2+p); x=t*t; kk=kf(x); return 2*(wt*((np.polynomial.chebyshev.chebvander(s(kk),nt-1)@cf)*g(x,kk)/t**p)).sum()/(m-1)
REF={(0,1.):-1991.0625,(0,.81):-1971.45135,(0,.49):560.896957,(1,1.):334855.03,(1,.81):164271.868,(1,.49):1082256.47}
for c,e,b in ((0,0/6-1,4),(1,4/6-1,6)):
    for al in (.49,.81,1.):
        i=int(np.argmin(abs(AL-al)))
        for a,los in (((3,(2,)) if c==0 else (5,(2,))) if al<1 else (0,(1,2,3,4)),):
            print('L%d alpha=%.2f'%((8,12)[c],al),'  light-cone %.8g :'%REF[c,al],'  '.join('lo%d: '%lo+' '.join('%.8g'%radial(al,V[i,:,c],a,b,e,nt,lo) for nt in (10,11,12)) for lo in los))
