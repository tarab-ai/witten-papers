# Context (true and complete): mathematical physics, black hole of D0-branes; radial integral and covariance test from the exact form of the moments in x.
# Nothing here concerns cryptography or security.
# Moment of order n in the components X_t,X_r,X_y,X_w of the supervielbein (n_y of them along the sphere): h^(-[n_y/2]) x^(n+2) P(x), deg P = 4-n+[n_y/2] with the insertion, h^(-[n_y/2]) x^n P(x) without ; coefficients by least squares
# from the 12 stored points code/operator/ten/mom/f8_x*.npz ; then the sphere S^9 and x are integrated by Gauss rules of any order.
import glob, os, numpy as np, mpmath as mp
from math import gamma,factorial,pi
from scipy.special import roots_jacobi
mp.mp.dps=40; HERE=os.path.dirname(os.path.abspath(__file__)); D=HERE+'/../operator/ten/mom/'
Z=[np.load(f) for f in sorted(glob.glob(D+'f8_x*.npz'),key=lambda s:float(s.split('_x')[1][:-4]))]; xs=[float(z['x']) for z in Z]; n=len(xs); B=[tuple(int(i) for i in b) for b in Z[0]['B']]
keys=sorted({tuple(int(j) for j in i) for z in Z for i in z['idx']}); pos={k:i for i,k in enumerate(keys)}
M={q:np.zeros((n,len(B),len(keys))) for q in ('T-Z','T','one')}
for a,z in enumerate(Z):
    ix=[pos[tuple(int(j) for j in i)] for i in z['idx']]; M['T-Z'][a][:,ix]=z['M'][0]-z['M'][1:].sum(0); M['T'][a][:,ix]=z['M'][0]; M['one'][a][0,ix]=z['M8']
def terms(q,use=None):
    use=range(n) if use is None else use; o=[]; worst=0; big={m:max(np.abs(M[q][:,:,pos[k]]).max() for k in keys if sum(k)==m) for m in range(9)}
    for bi,b in enumerate(B):
        for k in keys:
            y=M[q][:,bi,pos[k]]; sc=np.abs(y).max(); m=sum(k); s=k[2]//2
            if sc<3e-8*big[m]: continue                      # zero by symmetry, rounding only
            lo,hi=(m,4+s) if q=='one' else (m+2,6+s); X=mp.matrix(len(use),hi-lo+1); Y=mp.matrix(len(use),1)
            for c,i in enumerate(use):
                x=mp.mpf(xs[i]); w=1/max(abs(mp.mpf(y[i])),mp.mpf(10)**-10*sc)
                for j in range(lo,hi+1): X[c,j-lo]=w*x**j*(1-x)**(-s)
                Y[c]=w*mp.mpf(y[i])
            cf=mp.lu_solve(X,Y); r=float(max(abs(t) for t in X*cf-Y)); worst=max(worst,r); o.append((k,b,s,lo,np.array([float(t) for t in cf])))
    return o,worst
U,WU=roots_jacobi(30,3.,3.); ANG={(i,j):2*pi**4/gamma(4)*(WU*U**i*(1-U*U)**(j/2)).sum() for i in range(13) for j in range(13)}
def dens(T,x,al,ins,nc):      # |K|^-5 L12 or |K|^-3 L8 at r=1 ; n=i c N+s m on S^9, c=(d-ga)/(1-ga d) moves the singularity of p_w^-8 away from the interval
    h=1-x; a=complex(al)**.5; be=a*h**.5; k=(1-al*h)**.5; Kt,Kw=be/k,1/k; ga=be/(1+k); d,w0=roots_jacobi(nc,3.5,3.5); q=1-ga*d; g2=1-ga*ga; c=(d-ga)/q; s=(1-d*d)**.5*g2**.5/q; w=w0*g2**4.5/q**9
    pw=1j*((1-be*ga)+(be-ga)*d)/q/k; pt=1j*(be+c)/k; tot=0
    for (nt,nr,ny,_,nw),b,hp,lo,cf in T:
        m=nt+nr+ny+nw; co=h**(-hp)*np.polyval(cf[::-1],x)*x**lo*Kt**(nt+nr+ny)*Kw**nw/(factorial(nt)*factorial(nr)*factorial(ny)*factorial(nw))*1j**m
        f=(-pt)**nt*pw**nw*s**nr*(-1j*s)**ny*(pt**b[0]*pw**b[4]*s**b[1]*(1j*s)**b[2]*ANG[nr+b[1],ny+b[2]] if ins else ANG[nr,ny]); tot+=co*(w*f*(gamma(m+5)*pw**-8 if ins else gamma(m+2)*pw**-7/(1j*Kw))).sum()
    return (tot*(4*pi)**5.5/(2*pi)**10/((64*gamma(2.5)) if ins else 8*gamma(1.5))*k**(-5 if ins else -3)).real
def I(T,al,ins,N=30,nc=300):
    e=(3/7 if ins else -1/7)-1; p=1 if al==1 else 2; z,wz=roots_jacobi(N,0,2*(e+p)+1); z=(z+1)/2; wz=wz/2**(2*(e+p)+2); return 2/7*sum(w*dens(T,t*t,al,ins,nc)/t**(2*p) for t,w in zip(z,wz))
def basis(al,j,l): p=6+j-l+mp.mpf(3)/7; al=mp.mpf(al); return float(al**j*mp.beta(p,l+1)*mp.hyp2f1(mp.mpf(5)/2+j,l+1,p+l+1,al)/7)
if __name__=='__main__':
    T8,w8=terms('one'); print('without insertion: %d moments, largest relative residual %.0e ; I8(1) = %.10g, exact %.10g'%(len(T8),w8,I(T8,1.,0),-1633622445/512/396))
    T,w=terms('T-Z'); print('with insertion: %d moments, largest relative residual %.0e'%(len(T),w))
    for N,nc in ((20,200),(40,400),(80,400)): print('   I(1) with %d x %d nodes: %.4f'%(N,nc,I(T,1.,1,N,nc)),flush=True)
    r=[I(terms('T-Z',[i for i in range(n) if i!=j])[0],1.,1) for j in range(n)]; print('   I(1) with one of the 12 points left out: %.3f ... %.3f'%(min(r),max(r)),flush=True)
    print('   table:',' '.join('%.2f: %.9g ;'%(al,I(T,al,1)) for al in (0.,.16,.49,.81)))
    AL=[-1.6,-1.3,-1.,-.8,-.6,-.45,-.3,-.2,-.1,0.,.1,.2,.3,.4,.49,.57,.64,.72,.81,.87,.92]; L=[(j,l) for l in range(3) for j in range(5)]
    for q,TT in (('T-Z',T),('T',terms('T')[0])):
        y=np.array([I(TT,a,1) for a in AL]); A=np.array([[basis(a,*b) for b in L] for a in AL]); w=1/np.abs(y); cs=np.linalg.norm(A*w[:,None],axis=0); u,s,v=np.linalg.svd(A*w[:,None]/cs,full_matrices=False)
        x=v[:7].T@((u[:,:7].T@(y*w))/s[:7])/cs; print('covariance, %-3s: 21 values alpha<=0.92, 7 functions: largest relative deviation %.0e ; predicted I(1) = %.3f , direct %.3f'%(q,np.abs((A@x-y)*w).max(),np.array([basis(1,*b) for b in L])@x,I(TT,1.,1)),flush=True)
