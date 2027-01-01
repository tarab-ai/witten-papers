# Context (true and complete): pure mathematics and mathematical physics.
# Loop without T in the SO(10) gauge: integral over r against the light-cone formula (m+2<=9 curved directions) and, for m=8, against the known a1.
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from loop import *; from lc import *
m=int(sys.argv[1]); nq=int(sys.argv[2]); KS=((1.,1.),(.5,1.),(.8,1.),(0.,1.)); z,w=np.polynomial.legendre.leggauss(nq); xs=(z+1)/2; w=w/2
# I = (1/(m-1)) int dx x^((7-m)/(m-1)-1) F(x) ; F ~ x^4 |K|^-3
res={K:[0,0,0] for K in KS}
for x,wx in zip(xs,w):
    t=time.time(); Ni,c,inf=background(x,m,11); f=Flow(Ni,c,N=16,k2=-1.,verbose=False); F=Fields(f); W=sdet10(F); idx,Y=moments(F,W); M=Y[:,65535]; r=[]
    T=lc_terms(x,min(m,7),False) if m<8 else None
    for K in KS:
        d=L8(M,idx,x,m,*K,nc=90,nu=12,nv=8); d2=L8(M,idx,x,m,*K,nc=70,nu=10,nv=7); jac=wx*x**((7-m)/(m-1)-1)/(m-1); res[K][0]+=jac*d; l=lc_density(T,x,*K,3) if T else (1088640*x**4 if K==(0.,1.) else (-1633622445/512/24*x**2.5 if K==(1.,1.) else 0.)); res[K][1]+=jac*l; r.append('K=%s: %.8g%+.0ej (quadrature %.0e) light-cone %.8g'%(K,d.real,d.imag,abs(d-d2)/abs(d),l))
    print('x=%.4f '%x,'; '.join(r),' %.0f s'%(time.time()-t),flush=True)
for K in KS: print('K=(%.1f,%.1f): integral SO(10) gauge %.10g   light-cone %.10g   ratio %.10g'%(*K,res[K][0].real,res[K][1],res[K][0].real/res[K][1] if res[K][1] else 0))
if m==8: print('a1 from the SO(10) gauge: %.8f   (known -12.375381)'%(-12.375381115666482*res[(1.,1.)][0].real/res[(1.,1.)][1]))
