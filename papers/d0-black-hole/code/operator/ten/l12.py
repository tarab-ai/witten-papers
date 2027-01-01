# Context (true and complete): pure mathematics and mathematical physics.
# Moments int d^16 Theta sdet10 Phi T(p) X^n at one radial point, for all null p in the span of t,r,y,(s),w ; stored in mom/. Arguments: m, number of nodes, [which]
import sys,os; sys.path.insert(0,__file__.rsplit('/',1)[0])
from loop import *; from tform import TF
HERE=__file__.rsplit('/',1)[0]
def mons(flat):              # monomials (t,r,y,s,w) of degree 4 with y-power 0 or 1
    return np.array([e for e in itertools.product(range(5),repeat=5) if sum(e)==4 and e[2]<2 and (flat or e[3]==0)])
def mval(P,B): return np.prod(P[:,None,:]**B[None],axis=2)
def samples(flat,rng):
    n=len(mons(flat)); best=None
    for _ in range(200):
        P=rng.normal(size=(n,5)); P[:,3]*=flat; P[:,2]=np.sign(P[:,2])*np.sqrt(np.abs(-P[:,0]**2+P[:,1]**2+P[:,3]**2+P[:,4]**2)); 
        bad=-P[:,0]**2+P[:,1]**2+P[:,3]**2+P[:,4]**2<0
        P[bad,0]*=.3*np.sqrt((P[bad,1]**2+P[bad,3]**2+P[bad,4]**2))/np.abs(P[bad,0]); P[:,2]=np.sign(P[:,2])*np.sqrt(-P[:,0]**2+P[:,1]**2+P[:,3]**2+P[:,4]**2); P/=np.linalg.norm(P,axis=1)[:,None]
        c=np.linalg.cond(mval(P,mons(flat)))
        if best is None or c<best[0]: best=(c,P)
    return best
def zgrid(nq): z,w=np.polynomial.legendre.leggauss(nq); z=(z+1)/2; return z*z,w*z           # x=z^2, dx=2z dz, weight w/2*2z
PC=('t','H','dG','G2','GGg3','GGg3g2')
def compute(x,m,N=16,log=True,extra=4):
    """insertion t - Z(v), v = fermionic velocity on the trajectory that stays in the gauge; moments of t and of the five pieces of Z (coefficients of t_invariant.out included).
    Parities (y,s: reflection together with a sphere direction; t: together with a sphere direction) reduce the number of momenta; the surplus momenta give the error."""
    fn='%s/mom/f%d_x%.10f.npz'%(HERE,m,x)
    if os.path.exists(fn): return np.load(fn)
    t0=time.time(); flat=m%2; Ni,c,inf=background(x,m,11); f=Flow(Ni,c,N=N,k2=-1.,verbose=False); F=Fields(f); W=sdet10(F)
    Phi=mp(F.e,[120],[0],[1.],1); idx,Y8=moments(F,W); W12=prod(W,Phi,one,N); idx,Y=moments(F,W12)
    if not flat: sel=idx[:,3]==0; idx=idx[sel];Y=Y[sel];Y8=Y8[sel]
    M8=Y8[:,65535].copy(); del Y8; S=TF(F); B=mons(flat); par=lambda t,y,s: t%2*4+y%2*2+s%2
    cb=par(B[:,0],B[:,2],B[:,3]); cn=par(idx[:,1]+idx[:,2]+idx[:,3],idx[:,2],idx[:,3]); ns=max(np.bincount(cb))+extra; best=None; rng=np.random.default_rng(5)
    for _ in range(300):
        P=rng.normal(size=(ns,5)); P[:,3]*=flat; P[:,0]*=.5; q=-P[:,0]**2+P[:,1]**2+P[:,3]**2+P[:,4]**2
        if (q<=0).any(): continue
        P[:,2]=np.sign(P[:,2])*q**.5; P/=np.linalg.norm(P,axis=1)[:,None]; V=mval(P,B); co=max(np.linalg.cond(V[:,cb==j]) for j in set(cb))
        if best is None or co<best[0]: best=(co,P)
    Yc=Y[:,65535^np.arange(65536)]; Yc*=SG[65535^np.arange(65536)][None]; del Y; cond,P=best; V=mval(P,B); R=np.zeros((len(PC),ns,len(idx))); t1=time.time()
    for i,p5 in enumerate(P):
        p=np.zeros(11); p[list(DIR)]=p5; S.setp(p); R[0,i]=Yc@dens_(S.T()); z=S.Z(S.vel())
        for j,nm in enumerate(PC[1:]): R[j+1,i]=Yc@dens_(z[nm])
    M=np.zeros((len(PC),len(B),len(idx))); err=np.zeros(len(PC))
    for q in set(cn):
        n=cn==q; b=cb==q
        for j in range(len(PC)):
            if b.any(): sol=np.linalg.lstsq(V[:,b],R[j][:,n],rcond=None)[0]; M[j][np.ix_(np.nonzero(b)[0],np.nonzero(n)[0])]=sol; res=V[:,b]@sol-R[j][:,n]
            else: res=R[j][:,n]
            err[j]=max(err[j],np.abs(res).max()/max(np.abs(R[j]).max(),1e-300))
    np.savez(fn,idx=idx,B=B,M=M,M8=M8,x=x,err=err)
    if log: print('m=%d x=%.6f: fields %.0f s, insertion %.0f s, %d momenta for at most %d monomials, condition %.0f, largest residual of the fit %.1e'%(m,x,t1-t0,time.time()-t1,ns,ns-extra,cond,err.max()),flush=True)
    return np.load(fn)
if __name__=='__main__':
    m=int(sys.argv[1]); nq=int(sys.argv[2])
    for x in zgrid(nq)[0]: compute(x,m)
