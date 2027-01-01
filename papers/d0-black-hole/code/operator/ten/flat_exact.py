# Context (true and complete): pure mathematics and mathematical physics.
# K=(0,1): the density is a polynomial in x (orders R^2..R^6 : x^2..x^6), so five radial points give the radial integral exactly.
import sys,re; import numpy as np
fn,m=sys.argv[1],int(sys.argv[2]); X=[];A=[];B=[]
for l in open(fn):
    r=re.match(r'x=(\S+) K=\(0\.0, 1\.0\).*L12 (\S+) \(light-cone (\S+)\)',l)
    if r: X.append(float(r[1]));A.append(float(r[2]));B.append(float(r[3]))
n=len(X); z,w=np.polynomial.legendre.leggauss(n); x=((z+1)/2)**2; e=(11-m)/(m-1)-1; V=x[:,None]**np.arange(2,2+n)
for nm,v in (('t-Z',A),('light-cone',B)):
    if np.isnan(v).any(): continue
    c=np.linalg.solve(V,np.array(v)); print('m=%d %-10s coefficients of x^2.. : %s   radial integral %.8g'%(m,nm,np.array2string(c,precision=8),(c/(np.arange(2,2+n)+e+1)).sum()/(m-1)))
