# Context (true and complete): pure mathematics and mathematical physics.
# K = a d_t + d_w. At each radial point k^5 L12 (k^3 L8) is a polynomial in y = a^2/k^2, k^2 = 1-a^2 h; its coefficients c_j(x) are polynomials in x.
# For K=(1,1), k^2=x: L12 x^(5/2), L8 x^(3/2) = Laurent polynomials in x. Radial integrals are taken exactly after the fit. Arguments: m [list of powers tested]
import sys,glob; sys.path.insert(0,__file__.rsplit('/',1)[0])
from l12 import *
def points(m):
    o=[]
    for fn in glob.glob('%s/mom/f%d_x*.npz'%(HERE,m)): D=np.load(fn); o.append((float(D['x']),D))
    return sorted(o,key=lambda t:t[0])
def dens(D,x,m,K,nc=None,nu=16,nv=10):
    k=(K[1]**2-K[0]**2*(1-x))**.5; nc=nc or int(min(400,60+14/k)); T=lambda P: mval(P,D['B']); MT=D['M'][0]-D['M'][1:].sum(0)
    return L8(D['M8'],D['idx'],x,m,*K,nc=nc,nu=nu,nv=nv).real,L12(MT,D['idx'],T,x,m,*K,nc=nc,nu=nu,nv=nv).real
def fit(xs,v,lo,n,s):           # v = x^s sum_{i<n} c_i x^(lo+i) ; least squares relative to |v|; returns c, largest residual
    V=xs[:,None]**(s+lo+np.arange(n)); w=1/np.abs(v); cs=np.linalg.norm(V*w[:,None],axis=0); c=np.linalg.lstsq(V*w[:,None]/cs,v*w,rcond=None)[0]/cs; return c,np.abs(V@c-v).max()/np.abs(v).max()
def integral(c,lo,s,m,which): e=((11-m) if which==12 else (7-m))/(m-1)-1; q=s+lo+np.arange(len(c))+e+1; return (c/q).sum()/(m-1)
