# Context (true and complete): pure mathematics and mathematical physics.
# Radial integrals of the loop with and without T from the stored moments, K=a d_t+b d_w; for m<=7 comparison with the light-cone formula (T alone).
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from l12 import *; from lc import *
m=int(sys.argv[1]); nq=int(sys.argv[2]); KS=((1.,1.),(.9,1.),(.7,1.),(.4,1.),(0.,1.)); xs,ws=zgrid(nq); R={}; lcd={}
if m<8:
    fn='%s/mom/lc_m%d_n%d.npy'%(HERE,m,nq)
    if os.path.exists(fn): lcd=np.load(fn,allow_pickle=True).item()
    else:
        for x in xs: lcd[x]=(lc_terms(x,m,False),lc_terms(x,m,True))
        np.save(fn,lcd,allow_pickle=True)
PT={}
for x,w in zip(xs,ws):
    D=compute(x,m); MT=D['M'][0]-D['M'][1:].sum(0)
    for K in KS:
        kw=dict(nc=90,nu=14,nv=9); d8=L8(D['M8'],D['idx'],x,m,*K,**kw); T=lambda P: mval(P,D['B']); pc=np.array([L12(M,D['idx'],T,x,m,*K,**kw) for M in D['M']]); d12=pc[0]-pc[1:].sum(); d12b=L12(MT,D['idx'],T,x,m,*K,nc=70,nu=12,nv=8)
        l8=l12=np.nan
        if m<8: l8,l12=lc_density(lcd[x][0],x,*K,3),lc_density(lcd[x][1],x,*K,5)
        r=R.setdefault(K,np.zeros(5)); g=w*x**((11-m)/(m-1)-1)/(m-1); r+=np.array([w*x**((7-m)/(m-1)-1)*d8.real/(m-1),w*x**((7-m)/(m-1)-1)*l8/(m-1),g*d12.real,g*l12,0]); r[4]=max(r[4],abs(d12-d12b)/abs(d12)); PT[K]=PT.get(K,0)+g*pc.real
        if '-v' in sys.argv: print('x=%.4f K=%s  L8 %.8g (light-cone %.8g)  L12 %.8g (light-cone %.8g)'%(x,K,d8.real,l8,d12.real,l12))
for K,r in R.items(): print('m=%d (%d curved directions), %d points, K=(%.1f,%.1f): without T %.9g, light-cone %.9g, ratio %.8f ; with t-Z %.9g, light-cone %.9g, ratio %.8f ; quadrature in p %.0e'%(m,m+2,nq,*K,r[0],r[1],r[0]/r[1],r[2],r[3],r[2]/r[3],r[4]),flush=True)
for K,r in PT.items(): print('   K=%s integrals of '%(K,)+', '.join('%s %.7g'%z for z in zip(PC,r)))
