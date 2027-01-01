# Context (true and complete): pure mathematics and mathematical physics.
# Radial integrals of the loops without (L8) and with (L12) the insertion t-Z(v) for K=(a,1) from all stored points.
# Fit basis: powers of x for a<1 (density analytic in x), powers of z=sqrt(x) for a=1 ; exact integration. Error = spread over bases and over omission of one point.
# m=7: comparison with the light-cone values of radial_z7_5points.out. m=8: conversion into a1 and a2 (formulas of a2_value.py).
import sys,re,io,contextlib; sys.path.insert(0,__file__.rsplit('/',1)[0])
from radial import *
m=int(sys.argv[1]); P=points(m); xs=np.array([x for x,_ in P]); n=len(xs); print('m=%d (%d curved directions), %d points'%(m,m+2,n),np.round(xs,4)); ref={}
for l in open(HERE+'/radial_z7_5points.out'):
    r=re.match(r'K=\((\S+),(\S+)\) (L\d+) .*light-cone (\S+)',l)
    if r: ref[(float(r[1]),float(r[2])),r[3]]=float(r[4])
def est(v,a,which):
    e=((11-m) if which==12 else (7-m))/(m-1)-1; u=xs if a<1 else xs**.5; J=1 if a<1 else 2; w=1/np.maximum(np.abs(v),1e-4*np.abs(v).max()); al=[]
    def one(ix,lo,nn): V=u[ix][:,None]**(lo+np.arange(nn)); cf=np.linalg.lstsq(V*w[ix][:,None],v[ix]*w[ix],rcond=None)[0]; return (cf*J/(lo+np.arange(nn)+J*(e+1))).sum()/(m-1)
    los=((2,) if which==12 else (2,)) if a<1 else (1,2)
    main=one(np.arange(n),los[0],n); al=[one(np.arange(n),lo,nn) for lo in los for nn in (n-2,n-1,n)]+[one(np.delete(np.arange(n),i),los[0],n-1) for i in range(1,n-1)]
    return np.median(al),np.percentile(np.abs(np.array(al)-np.median(al)),80)
KS=(1.,.9,.7,.4,0.); R={}
for a in KS:
    v=np.array([dens(D,x,m,(a,1.)) for x,D in P]); v2=np.array([dens(D,x,m,(a,1.),nc=80+int(20/(1-a*a*(1-x))**.5),nu=13,nv=8) for x,D in P]); q=np.abs(v/v2-1).max(0)
    if '-v' in sys.argv: print('a=%.1f  L8'%a,np.array2string(v[:,0],precision=9),' L12',np.array2string(v[:,1],precision=9))
    for c,which in ((0,8),(1,12)):
        I,er=est(v[:,c],a,which); R[a,which]=(I,er); rf=ref.get(((a,1.),'L%d'%which)) if m==7 else None
        print('K=(%.1f,1) L%-2d integral %.9g +- %.1g   quadrature in p %.0e'%(a,which,I,er,q[c])+('   light-cone %.9g   ratio %.7f'%(rf,I/rf) if rf else ''),flush=True)
if m==8:
    sys.path.insert(0,HERE.rsplit('/',1)[0])
    with contextlib.redirect_stdout(io.StringIO()): import a2_value as av
    # a1: density Q x^(5/2) gives I8 = Q/512/24 int x^(-1/7-1+5/2) dx/7 ; a2: I of a2_value.py
    q8=1/(24*7*(5/2-1/7)); I,er=R[1.,8]; Q=I/q8; print('a1 = %.6f +- %.0e   (known %.6f, Q known -1633622445/512)'%(av.a1(Q),abs(av.a1(er/q8)),av.a1(-1633622445/512)))
    un=av.a2((1,0,0))*(7*4-14.5); I,er=R[1.,12]; print('a2 = %.5f +- %.0e   from the radial integral I = %.8g'%(un*I,abs(un*er),I))
