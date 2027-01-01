# Context (true and complete): pure mathematics and mathematical physics.
# How large may an additional scalar with ten antisymmetric indices (S1,S2,S3 of scalars10.py) be, given the agreement of so10_ten_*.out with the T-dual light-cone values?
import sys,re,os; sys.dont_write_bytecode=True; sys.path.insert(0,__file__.rsplit('/',1)[0])
import scalars10 as s, numpy as np
from so10_ten import sets
from kasner import *
from scipy.special import gamma
W=[];D=[];k2=5.04189975250222e-6
for (nz,mult,Qz,g1,g2),f in (((6,1,.5,-.9,-.9),'a'),((2,5,.3,-.9,.9),'b'),((2,5,.1,-.9,.9),'c')):
    fn=__file__.rsplit('/',1)[0]+'/so10_ten_%s%s.out'%(f,'_second' if sys.argv[1:]==['second'] else '')
    t=open(fn).read() if os.path.exists(fn) else ''
    m=re.search(r'light-cone value rho\^-12 Mellin = (\S+)',t); n=re.search(r'T-Z\(v\) : rho\^-12 Mellin = (\S+)',t)
    if not m or not n: continue
    Qy,Qz,Qi,u=sets(nz,mult,Qz,(g1,g2)); pM,py,p,rho,S=exponents(Qy,[Qz]+[Qi]*nz+[u]*mult); w=s.scal(s.kas([pM,py]+list(p[1:])))*rho**-12*mellin([1.],2.5,-20/(S+1))/s.SCH; d=float(n[1])-float(m[1]); W.append(w);D.append(d)
    print('case %s: A-B = %.4g, relative %.1e ; one scalar alone: change of I %s, change of a2 %s'%(f,d,d/float(m[1]),np.round(d/w,1),np.round(k2*d/w,5)))
W=np.array(W);D=np.array(D)
# S3 = S2 - S1/2 (Bianchi identity), so two are independent
for i,j in ((0,1),(0,2),(1,2)): x=np.linalg.solve(W[[i,j]][:,:2],D[[i,j]]); print('S1 and S2 together, cases %s,%s: changes of I'%('abc'[i],'abc'[j]),np.round(x,0),' change of a2 %.4f'%(k2*x.sum()))
