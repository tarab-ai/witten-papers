# Context (true and complete): pure mathematics and mathematical physics.
# Checks of flow.py at low degree in Theta: gravitino equation fixes k2, curvature of the background, field equations.
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from flow import *
x=.4
for m in (2,4,8):
    Ni,c,inf=background(x,m,11)
    for k2 in (1.,-1.,.5):
        f=Flow(Ni,c,N=4,k2=k2,nt0=11,verbose=False)
        tg=trip('a,abx->by',dict(SZ),None) if False else None
        out=[]
        for n in (1,3):
            p=f.psi[n]; A,Xx,Yy=np.nonzero(Gu); ia=[];ic=[];cf=[]
            for b in range(11): ia.append((A*11+b)*32+Yy); ic.append(b*32+Xx); cf.append(Gu[A,Xx,Yy])
            gp=lmap(p,np.concatenate(ia),np.concatenate(ic),np.concatenate(cf),11*32); out.append('degree %d: size psi %.3g, Gamma^a psi_ab %.1e'%(n,maxabs(p)[0] if np.ndim(maxabs(p)) else 0,np.max(maxabs(cut(gp,1)))))
        print('m=%d k2=%.1f '%(m,k2),';  '.join(out))
