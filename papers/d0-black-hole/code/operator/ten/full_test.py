# Context (true and complete): pure mathematics and mathematical physics.
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from flow import *; import resource
m=int(sys.argv[1]); N=int(sys.argv[2]); t=time.time(); Ni,c,inf=background(.4,m,11); f=Flow(Ni,c,N=N,k2=-1.,nt0=11,verbose=True)
for n in range(1,N+1,2):
    p=f.psi[n]; A,Xx,Yy=np.nonzero(Gu); ia=[];ic=[];cf=[]
    for b in range(11): ia.append((A*11+b)*32+Yy); ic.append(b*32+Xx); cf.append(Gu[A,Xx,Yy])
    if p is None or len(p.mono)==0: print(n,'zero'); continue
    gp=lmap(p,np.concatenate(ia),np.concatenate(ic),np.concatenate(cf),11*32); print('degree %d: |psi| by Taylor order %s ; Gamma.psi %s'%(n,np.array2string(maxabs(p),precision=2),np.array2string(np.atleast_1d(maxabs(gp)),precision=1)))
print('%.0f s, %.1f GB'%(time.time()-t,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**30))
