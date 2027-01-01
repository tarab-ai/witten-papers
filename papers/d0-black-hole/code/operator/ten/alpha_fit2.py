# Context (true and complete): pure mathematics and mathematical physics.
# As alpha_fit.py, with alpha in [-1.6,1]: weighted fit of the covariant form to the radial integrals, each with its own error (spread over degree of the radial fit).
# Number of coefficients: j<=4+l by counting of indices; J=5,6 per l as control. Arguments: m
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from radial import *
from numpy.polynomial import chebyshev as Ch
m=int(sys.argv[1]); P=points(m); xs=np.array([x for x,_ in P]); n=len(xs); TO='tonly' in sys.argv; fn='%s/mom/alpha2_m%d_n%d%s.npz'%(HERE,m,n,'_t' if TO else '')
AL=np.array([-1.6,-1.3,-1.,-.8,-.6,-.45,-.3,-.2,-.1,0.,.1,.2,.3,.4,.49,.57,.64,.72,.81,.87,.92,.96,.985,1.])
if os.path.exists(fn): Z=np.load(fn); V=Z['V']
else:
    if TO:                    # control: insertion t alone, without Z(v)
        P=[(x,dict(M=np.concatenate([D['M'][:1],0*D['M'][1:]]),M8=D['M8'],idx=D['idx'],B=D['B'])) for x,D in P]
    V=np.array([[dens(D,x,m,(complex(al)**.5,1.),nc=int(50+10/(1-max(al,0)*(1-x))**.5),nu=12,nv=8) for x,D in P] for al in AL]); np.savez(fn,AL=AL,V=V,xs=xs)
def rint(v,al,which,deg,lo):
    e=((11-m) if which==12 else (7-m))/(m-1)-1; kk=(lambda x:np.sqrt(np.abs(1-al*(1-x)))) if abs(al)>1e-3 else (lambda x:x); a_,b_=kk(0.),kk(1.); s=lambda x:(2*kk(x)-a_-b_)/(b_-a_); w=1/np.maximum(np.abs(v),1e-4*np.abs(v).max()); A=Ch.chebvander(s(xs),deg)*xs[:,None]**(lo/2)
    c=np.linalg.lstsq(A*w[:,None],v*w,rcond=None)[0]; q=2*e+1+lo; z,wz=roots_jacobi(100,0,q); z=(z+1)/2; wz=wz/2**(q+1); return 2*(wz*(Ch.chebvander(s(z*z),deg)@c)).sum()/(m-1)
def basis(al,which,L):
    e=((11-m) if which==12 else (7-m))/(m-1)-1; z,w=np.polynomial.legendre.leggauss(300); z=(z+1)/2; w=w/2; x=z*z; h=1-x; j0=(6,-2.5) if which==12 else (4,-1.5)
    return np.array([(w*2*z**(2*e+1)*al**j*(1-al*h)**(j0[1]-j)*x**(j0[0]+j-l)*h**l).sum()/(m-1) for j,l in L])
def estimates(c,which):
    I=[];er=[]
    for i,al in enumerate(AL):
        r=[rint(V[i,:,c],al,which,d,lo) for d in range(n-5,n) for lo in ((2,3) if al==1 else (4,))]; I.append(np.median(r)); er.append(np.percentile(np.abs(r-np.median(r)),75)*1.5+1e-10*abs(np.median(r)))
    return np.array(I),np.array(er)
if __name__=='__main__':
    REF={(1.,8):-1991.0625,(1.,12):334855.03,(.81,8):-1971.45135,(.81,12):164271.868,(.49,12):1082256.47,(.49,8):560.896957}; rng=np.random.default_rng(4)
    print('insertion','t alone (control)' if TO else 't-Z(v)'); ER=None
    for c,which,sets in ((0,8,[[(j,0) for j in range(J)] for J in (5,6)]),(1,12,[[(j,l) for l in range(3) for j in range(J+l*d)] for J,d in ((5,0),(5,1),(6,1))])):
        I,er=estimates(c,which); print('m=%d L%d: alpha, integral, error:'%(m,which),'; '.join('%.3g %.9g %.0e'%t for t in zip(AL,I,er)))
        for L in sets:
            w=1/er; A=np.array([basis(al,which,L) for al in AL]); cs=np.linalg.norm(A*w[:,None],axis=0); U,sv,Vt=np.linalg.svd(A*w[:,None]/cs,full_matrices=False); k=sv>1e-13*sv[0]; f=lambda I_: (Vt[k].T@((U[:,k].T@(I_*w))/sv[k]))/cs
            d=f(I); chi=((A@d-I)*w); b=np.array([basis(al,which,L) for al in (1.,.81,.49)]); mc=np.array([b@f(I+er*rng.normal(size=len(I))) for _ in range(300)]).std(0)*max(1,(chi@chi/(len(I)-k.sum()))**.5)
            print('  L%d, %d coefficients, rank %d, chi^2/dof %.2g, largest deviation %.1f errors:  alpha=1: %.9g +- %.1g  .81: %.9g +- %.1g  .49: %.9g +- %.1g'%(which,len(L),k.sum(),chi@chi/(len(I)-k.sum()),np.abs(chi).max(),*[q for t in zip(b@d,mc) for q in t]),flush=True)
        if m==7: print('  light-cone at alpha = 1, .81, .49:          ',REF[1.,which],REF[.81,which],REF[.49,which],flush=True)
