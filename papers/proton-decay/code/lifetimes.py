# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography or security.
# Full digits behind Tables 1 and 3 and the numbers of Sections 2.2 and 11, with the functions of p2_running.py.
import sys,os; sys.dont_write_bytecode=True; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, p2_running as R
def val(m,extra=None,mex=None,f=None):
    F=R.run(*m,extra=extra,mex=mex); M,a,mT=R.triplet(F,17.4 if extra else 17.5); A=R.AS_from_MZ(F,np.log(M)); return M,1/a,mT,A,R.tau(M,a,8,A)/1e34,F
s=(.15**2+.2**2+.25**2)**.5/1.59; lo,hi=1/(1+s)**2,1/(1-s)**2; print('lattice: relative error %.4f, factors %.4f %.4f'%(s,lo,hi))
rows=[('1 TeV',(1e3,)*4),('3 TeV',(3e3,)*4),('10 TeV',(1e4,)*4),('.67, 2.5, 30',(670,2500,3e4,3e4))]
for n,m in rows:
    M,ai,mT,A,t,F=val(m); d=[R.tau(x,y,8,R.AS_from_MZ(F,np.log(x)))/1e34 for x,y in (R.cross(F,0,1),R.cross(F,0,2),R.cross(F,1,2),R.lsq(F))]
    print('%-14s M_GUT %.4f 1/a %.3f m_T %.3f A_S %.3f tau C^2 %.4f | C=.8 %.3f .5 %.3f .3 %.3f | C above %.4f %.4f %.4f | C=.5 / 7.8: %.3f | other definitions, largest factor %.3f'%(n,M/1e16,ai,mT/1e16,A,t,t/.64,t/.25,t/.09,(t/2.4)**.5,(t/7.8)**.5,(t/10)**.5,t/.25/7.8,max(max(x/t,t/x) for x in d)))
t10=val((1e4,)*4)[4]; print('10 TeV: C above with lattice error %.4f'%((t10*hi/2.4)**.5))
t3=val((3e3,)*4)[4]; print('10+10bar at 10 TeV: factor %.3f'%(val((3e3,)*4,R.F10,1e4)[4]/t3))
R.INPUT='B'; print('start of 1307.3536: factor %.3f'%(val((3e3,)*4)[4]/t3)); R.INPUT='MR'
g=[(val((670,2200,h,sc))[4],h,sc) for h in (200,1e3,1e4,1e5,1e6) for sc in (2e3,1e4,1e5,1e6,1e7)]; print('grid: min %.4f at %g %g, max %.4f at %g %g, with lattice error %.4f'%(min(g)+max(g)+(max(g)[0]*hi,)))
print('higgsino 10^4 TeV: max over scalars %.4f, 10^5 TeV %.4f'%tuple(max(val((670,2200,h,sc))[4] for sc in (2e3,1e4,1e5,1e6,1e7)) for h in (1e7,1e8)))
print('finer: gluino and wino above the limits give less: %.3f (wino 1 TeV) %.3f (gluino 3 TeV)'%(val((1e3,2200,1e6,2e3))[4],val((670,3e3,1e6,2e3))[4]))
A=np.pi**.5/2; print('limits %.4f %.4f %.4f ; C(z=1/4) %.5f'%(*[A*(k*6.34)**(-1/3) for k in (3,6,12)],A/4*(1-6.34/64)))
