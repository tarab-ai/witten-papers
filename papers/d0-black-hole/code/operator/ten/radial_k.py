# Context (true and complete): pure mathematics and mathematical physics.
# Radial integrals from the densities printed by radial_final.py -v, with the fit  v = x^(lo/2) * polynomial in k, k=sqrt(1-a^2 h) (k=sqrt(x) for a=1; branch point of the densities at k=0).
# Arguments: m, file. Error = spread over the lowest power lo and over the degree.
import sys,re; import numpy as np; sys.path.insert(0,__file__.rsplit('/',1)[0])
from numpy.polynomial import chebyshev as Ch
m=int(sys.argv[1]); t=open(sys.argv[2]).read(); xs=np.array([float(x) for x in re.search(r'exact points \[(.*?)\]',t,re.S)[1].split(',')]) if 'exact points' in t else np.array([float(a.split('_x')[1][:-4]) for a in sorted(__import__('glob').glob('%s/mom/f%d_x*.npz'%(__file__.rsplit('/',1)[0],m)))])
REF={(1.,8):-1991.0625,(1.,12):334855.03,(.9,8):-1971.45135,(.9,12):164271.868,(.7,8):560.896957,(.7,12):1082256.47,(.4,8):8978.08126,(.4,12):6567569.35,(0.,8):16086.,(0.,12):11927323.1}
from scipy.special import roots_jacobi
def integ(v,a,which,lo,deg):
    e=((11-m) if which==12 else (7-m))/(m-1)-1; kk=lambda x:(1-a*a*(1-x))**.5; k0=(1-a*a)**.5; s=lambda x:(2*kk(x)-1-k0)/(1-k0); f=lambda x:x**(lo/2); w=1/np.maximum(np.abs(v),1e-3*np.abs(v).max())
    V=Ch.chebvander(s(xs),deg)*f(xs)[:,None]; c,_,rk,sv=np.linalg.lstsq(V*w[:,None],v*w,rcond=None); res=np.abs(V@c-v).max()/np.abs(v).max()
    q=2*e+1+lo; z,wz=roots_jacobi(80,0,q); z=(z+1)/2; wz=wz/2**(q+1); x=z*z; return 2*(wz*(Ch.chebvander(s(x),deg)@c)).sum()/(m-1),res            # int dx x^e = 2 int z^(2e+1) dz
def table(a,c,which,v):
    n=len(xs); o=[]
    for lo in ((2,3,4) if a==1 else (4,)):
        r=[integ(v,a,which,lo,d)[0] for d in (n-4,n-3,n-2,n-1)]; o.append('x^(%d/2): '%lo+' '.join('%.9g'%z for z in r))
    print('K=(%.1f,1) L%-2d degrees %d..%d in k  '%(a,which,n-4,n-1)+' | '.join(o)+('   light-cone %.9g'%REF[a,which] if m==7 else ''))
if __name__=='__main__':
    for a in (1.,.9,.7,.4):
        r=re.search(r'a=%.1f  L8 \[(.*?)\]  L12 \[(.*?)\]'%a,t,re.S); v=[np.array([float(q) for q in g.split()]) for g in r.groups()]
        for c,which in ((0,8),(1,12)): table(a,c,which,v[c])
