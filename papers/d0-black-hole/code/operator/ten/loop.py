# Context (true and complete): pure mathematics and mathematical physics.
# On-shell form of the winding loop in the SO(10) covariant gauge. p = i Khat + n, n in the unit sphere S^9 orthogonal to K, null.
#  with T:    F = C5 |K|^-5 sum_n i^n Gamma(n+5)/n! int dOmega int d^16 Theta p_w^-8 sdet10 Phi T(p) qhat^n
#  without T: F = C3 |K|^-3 sum_n i^n Gamma(n+2)/n! int dOmega int d^16 Theta p_w^-7 sdet10 qhat^n /(i Khat_w)
#  qhat = Khat^t (e_t^a - delta_t^a) p_a + Khat^w (Phi-1) p_w.  Normalisation = that of loopdens.py.
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from fields2 import *
from math import gamma,pi,factorial
from scipy.special import roots_jacobi
DIR=(0,1,2,3,10)           # t,r,y,s,w
def dens_(F):               # even scalar field -> dense array over monomials
    o=np.zeros(65536)
    for d,a in F.items(): o[a.mono]=a.val[:,0]
    return o
MASK=np.arange(65536,dtype=np.uint16); _b=np.array([bin(i).count('1') for i in range(65536)])
def _sgn():                 # sign of Theta_u Theta_(complement u)
    s=np.zeros(65536,int)
    for u in range(65536):
        v=65535^u; c=0
        x=v
        while x:
            j=(x&-x).bit_length()-1; c+=_b[u>>(j+1)]; x&=x-1
        s[u]=-1 if c&1 else 1
    return s
SG=_sgn()
def moments(F,W,nmax=8):
    """Y[n] = W X^n as dense arrays, X_i = e_t^a-delta (a=t,r,y,s), Phi-1; returns list of multi-indices and matrix (len, 65536) of the complementary form."""
    X=[]
    for i,a in enumerate(DIR):
        comp=a if a!=10 else 120; x=mp(F.e,[comp],[0],[1.],1); x.pop(0,None); X.append(x)
    idx=[];Y=[]; 
    def rec(i,n,cur,left):
        if i==5: idx.append(tuple(n)); Y.append(dens_(cur)); return
        c=cur; rec(i+1,n+[0],c,left)
        for j in range(1,left+1):
            c=prod(c,X[i],one,F.N)
            if not c: break
            rec(i+1,n+[j],c,left-j)
    rec(0,[],W,nmax); Y=np.array(Y); return np.array(idx),Y
def integ16(Y,Td): return (Y[:,65535^np.arange(65536)]*SG[65535^np.arange(65536)][None])@Td     # int Theta_u Theta_(cu): Y first
def nodes(a,b,x,m,nc=24,nu=12,nv=8):   # points p (upper components t,r,y,s,w) and weights for int_{S^9} dOmega
    h=1-x; K=np.array([a*h**.5,b]); k=(b*b-a*a*h)**.5; Kh=K/k; Nh=np.array([K[1],K[0]])/k          # Kh^2=1 (signature -,+), Nh^2=-1
    c,wc=roots_jacobi(nc,3.5,3.5); u,wu=roots_jacobi(nu,3.,3.); vol=lambda d:2*pi**((d+1)/2)/gamma((d+1)/2)  # vol(S^d)
    P=[];W=[]
    nf=8-m       # flat directions (s among them) ; remaining S^7 = sphere part v, flat part sqrt(1-v^2)
    if nf==0: vs=[(1.,0.,vol(7))]
    else:
        z,wz=roots_jacobi(nv,(nf-2)/2,(m-2)/2)      # z=2v^2-1 ; measure v^(m-1)(1-v^2)^((nf-2)/2) dv
        vs=[(((1+y)/2)**.5,((1-y)/2)**.5,w*2**(-(nf-2)/2-(m-2)/2-2)*vol(m-1)*vol(nf-1)) for y,w in zip(z,wz)]
    for ci,w1 in zip(c,wc):
        s=(1-ci*ci)**.5
        for ui,w2 in zip(u,wu):
            q=(1-ui*ui)**.5
            for v,f,w3 in vs: P.append([1j*Kh[0]+1j*ci*Nh[0],s*ui,1j*s*q*v,s*q*f,1j*Kh[1]+1j*ci*Nh[1]]); W.append(w1*w2*w3)
    return np.array(P),np.array(W),Kh,k
LOW=np.array([-1,1,-1,1,1.])
def qpow(idx,P,Kh):         # coefficient of X^n in qhat^|n| / |n|!  : prod c_i^n_i/n_i!
    c=(P*LOW)*np.array([Kh[0]]*4+[Kh[1]]); o=np.ones((len(P),len(idx)),complex); fa=np.array([factorial(i) for i in range(20)])
    for i in range(5): o*=c[:,i:i+1]**idx[None,:,i]/fa[idx[:,i]]
    return o
def L8(M,idx,x,m,a,b,**kw):   # M = int Theta sdet10 X^n
    P,W,Kh,k=nodes(a,b,x,m,**kw); n=idx.sum(1); g=np.array([1j**i*gamma(i+2) for i in range(17)])[n]
    v=(W[:,None]*qpow(idx,P,Kh)*P[:,4:5]**-7).sum(0)@(g*M)/(1j*Kh[1]); return k**-3*v*(2*pi)**-10*(4*pi)**5.5/(gamma(1.5)*8)
def L12(MT,idx,Tfun,x,m,a,b,**kw):   # MT[beta,n] = int Theta sdet10 Phi T_beta X^n ; Tfun(P)-> (nodes,beta) monomials
    P,W,Kh,k=nodes(a,b,x,m,**kw); n=idx.sum(1); g=np.array([1j**i*gamma(i+5) for i in range(17)])[n]
    v=np.einsum('p,pb,pn,bn->',W*P[:,4]**-8,Tfun(P),qpow(idx,P,Kh),MT*g[None]); return k**-5*v*.5*(2*pi)**-10*(4*pi)**5.5/(gamma(2.5)*32)
