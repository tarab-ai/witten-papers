# Context (true and complete): pure mathematics and mathematical physics.
# Light-cone density (loopdens.py, insertion T, at most nine curved directions) on Kasner at r=1, K=(1 along M, z along y), and its radial (Mellin) integral.
import sys,time; sys.path.insert(0,__file__.rsplit('/',2)[0]+'/operator'); sys.path.insert(0,__file__.rsplit('/',1)[0]); sys.dont_write_bytecode=True
from kasner import *
from loopdens import terms,total
def jets(p):                        # curved directions only: 0=r, 1.. ; R, DR, DDR at r=1
    n=len(p); R=riem(p); w=-np.asarray(p)
    def D_(T,wt):                   # T scales as r^-wt
        o=np.zeros((n+1,)+T.shape); o[0]=-wt*T
        for a in range(1,n+1):
            for i in range(T.ndim):
                t=np.moveaxis(T,i,0); z=np.zeros_like(t); z[0]=w[a-1]*t[a]; z[a]=-w[a-1]*t[0]; o[a]+=np.moveaxis(z,0,i)
        return o
    DR=D_(R,2); return R,DR,D_(DR,3)
Z2=np.array([0.,.15,.4,.8,1.3,2.,3.,4.5,7.])
def poly(pM,py,rest,insert=True,z2=Z2,verbose=False):
    """coefficients of the polynomial f(z)(1+z^2)^nu, degree J in z^2"""
    rest=[x for x in rest if abs(x)>1e-10]; p=np.array([pM,py]+rest); D=len(p)+1; assert D<=9,D
    J=jets(p); nu,deg,base=(8.5,6,5) if insert else (5.5,4,3); v=[]; t0=time.time()
    for x in z2:
        z=x**.5; K=np.zeros(D);K[1]=1;K[2]=z; A=np.zeros((D,D)); A[0,1]=pM;A[0,2]=z*py; A-=A.T; T=terms(*J,K,A,insert=insert); v.append(total(T,(1+x)**.5,base)*(1+x)**nu)
        if verbose: print('   z^2=%.2f  %s  %.0f s'%(x,v[-1],time.time()-t0),flush=True)
    v=np.array(v); assert np.abs(v.imag).max()<1e-8*np.abs(v).max(); v=v.real; w=1/np.maximum(np.abs(v),1e-6*np.abs(v).max()); M=z2[:,None]**np.arange(deg+1); c=np.linalg.lstsq(M*w[:,None],v*w,rcond=None)[0]
    return c,np.abs((M@c-v)*w).max()
def value(Qy,rest,insert=True,**k):
    pM,py,p,rho,S=exponents(Qy,rest); c,res=poly(pM,py,list(p),insert,**k); n,sg,nu=(12,-20/(S+1),8.5) if insert else (8,-12/(S+1),5.5); return rho**-n*mellin(c,nu,sg),res,p
if __name__=='__main__':
    # alpha'^3 normalisation against tdual8 (Str form / 24)
    for mult,nz,Qz,br in (((4,),2,.3,0),((4,),2,-.1,0),((4,),2,.1,1),((1,2,1),2,.2,0)):
        s=solve(mult,Qz,br,nz,split=None if len(mult)==1 else [.3,-.1,0.])
        for ins in (False,True):
            t=time.time(); a=value(*s['A'],ins);b=value(*s['B'],ins); cu=lambda a:11-(np.abs(a[2])<1e-9).sum()
            print('%s: A curved %d: %.12g   B curved %d: %.12g   ratio %.10f   (fit residuals %.0e %.0e)  %.0f s   rest A %s B %s'%('zeta5, T' if ins else 'zeta3   ',cu(a),a[0],cu(b),b[0],a[0]/b[0],a[1],b[1],time.time()-t,np.round(a[2],3),np.round(b[2],3)),flush=True)
