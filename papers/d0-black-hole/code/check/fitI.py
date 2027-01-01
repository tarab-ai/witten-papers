# Context (true and complete): pure mathematics and mathematical physics.
# Own radial integration and covariant fit (18 functions, rank exactly 7) of the stored densities operator/ten/mom/alpha2_m8_n12.npz: prediction of I(alpha=1) from smaller alpha.
import numpy as np
from scipy.special import roots_jacobi
Z=np.load(__file__.rsplit('/',2)[0]+'/operator/ten/mom/alpha2_m8_n12.npz'); AL,V,xs=Z['AL'],Z['V'][:,:,1],Z['xs']
# own radial integral: k^5 * density * (covariant weight) as polynomial in h,... : density(x,al)= x^2 * poly(k) ; integrate by least squares in powers of (1-al h) half-integers
e=3/7-1
def I(v,al,deg):
    k=lambda x:np.sqrt(1-al*(1-x)) if abs(al)>1e-9 else x
    a,b=k(0.),k(1.); s=lambda x:(2*k(x)-a-b)/(b-a); w=1/np.abs(v)
    A=np.polynomial.legendre.legvander(s(xs),deg)*xs[:,None]**2; c=np.linalg.lstsq(A*w[:,None],v*w,rcond=None)[0]
    z,wz=roots_jacobi(120,0,2*(e+2)+1); z=(z+1)/2; wz=wz/2**(2*(e+2)+2); return 2*(wz*(np.polynomial.legendre.legvander(s(z*z),deg)@c)).sum()/7
def B(al,j,l):
    z,w=np.polynomial.legendre.leggauss(400); z=(z+1)/2;w=w/2;x=z*z;h=1-x; return (w*2*z**(2*e+1)*al**j*(1-al*h)**(-2.5-j)*x**(6+j-l)*h**l).sum()/7
L=[(j,l) for l in range(3) for j in range(5+l)]
for amax in (.5,.73,.82,.9,.97):
    u=AL<=amax; r=np.array([[I(V[i],AL[i],d) for d in (10,11)] for i in np.nonzero(u)[0]]); y=r[:,1]; er=np.abs(r[:,1]-r[:,0])+3e-9*np.abs(y)
    M=np.array([[B(al,*q) for q in L] for al in AL[u]])/er[:,None]; cs=np.linalg.norm(M,axis=0); U,sv,Vt=np.linalg.svd(M/cs,full_matrices=False)
    for rk in (7,8):
        x=Vt[:rk].T@((U[:,:rk].T@(y/er))/sv[:rk])/cs; res=(M@x-y/er); b=np.array([B(1.,*q) for q in L]); P=(b/cs)@Vt[:rk].T/sv[:rk]
        print('alpha<=%.2f: %d values, rank %d: I(1) = %.1f +- %.1f  chi2/dof %.2f  I(0)=%.7g  sv ratio %.1e'%(amax,u.sum(),rk,b@x,np.linalg.norm(P),res@res/max(1,u.sum()-rk),np.array([B(0.,*q) for q in L])@x,sv[rk-1]/sv[0]))
