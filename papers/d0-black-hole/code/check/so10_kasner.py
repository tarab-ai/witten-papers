# Context (true and complete): pure mathematics and mathematical physics.
# Loop with the insertion T-Z(v) in the SO(10) gauge (flow.py, fields2.py, tform.py of operator/ten) on Kasner with up to ten curved directions,
# K = d_M + z d_y orthogonal to the flat line w (slot 10). Own background, own integration over the momentum sphere (p_w^-8 integrated as analytic continuation), own algebra (gr.c).
# Slots: M=3 (+), y=0 (-), r=1, single direction=2 (-), pairs (4,5),(6,7),(8,9) each with equal exponents.
import sys,os,time,ctypes,itertools; sys.dont_write_bytecode=True
HERE=__file__.rsplit('/',1)[0]; sys.path.insert(0,HERE); sys.path.insert(0,__file__.rsplit('/',2)[0]+'/operator/ten')
from loop import *; from tform import TF
from kasner import exponents,mellin
from concurrent.futures import ThreadPoolExecutor
from scipy.special import beta as Beta
L=ctypes.CDLL(HERE+'/build/libgr.dylib'); P_=ctypes.c_void_p; L.mul.argtypes=[P_,P_,P_,ctypes.c_int]; L.horner.argtypes=[P_]*4; L.init()
CO=65535^np.arange(65536)
def bg(ps):
    ORD=11; inv=np.array([(-1.)**j for j in range(ORD)]); sh=np.zeros(ORD); sh[0]=1; c=np.zeros((11,11,11,ORD))
    for a,q in ps.items(): c[a,1,a]-=q*inv; c[a,a,1]+=q*inv
    return sh,c
# --- action of rotations by pi on Theta
U_=[i for i in range(32) if G[10][i,i]>0]
def act(M):                          # dense index map: (g.f)(Theta)=f(M Theta), M signed permutation on the 16 components
    M=M[np.ix_(U_,U_)]; assert np.allclose(np.abs(M).sum(1),1) and np.allclose(np.abs(M).max(1),1); pm=np.abs(M).argmax(1); sg=M[np.arange(16),pm].round()
    tgt=np.zeros(65536,int); s=np.ones(65536)
    for u in range(65536):
        A=[i for i in range(16) if u>>i&1]; q=[pm[i] for i in A]; w=1
        for i in A: w*=sg[i]
        inv_=sum(q[i]>q[j] for i in range(len(q)) for j in range(i+1,len(q))); s[u]=w*(-1)**inv_; tgt[u]=sum(1<<i for i in q)
    return tgt,s
def actc(M): t,s=act(M); return t,s*np.array([(-1)**(bin(u).count('1')//2) for u in range(65536)])   # planes of signature (-,+): M -> iM, so that Theta C Gamma^a Theta transforms as a vector
g1=act(G[0]@G[2]); g2_=actc(G[2]@G[3]); g3_=actc((G[4]@G[5]-G[5]@G[4])/2); GEN=[g1,g2_,g3_]; TOP=[s[65535] for _,s in GEN]
chars=lambda b:((-1)**(b[0]+b[2]),(-1)**(b[2]+b[3]),(-1)**b[4])
def project(U,b):
    for (t,s),ch,tp in zip(GEN,chars(b),TOP):
        V=np.zeros_like(U); V[t]=s*U; U=(U+ch*tp*V)/2
    return U
# monomials in (y,r,s,M,rho,w) of degree 4 on the null cone: power of y at most 1, power of w even
MON=np.array([b for b in itertools.product(range(5),repeat=6) if sum(b)==4 and b[0]<2 and b[5]%2==0]); CL={}
for i,b in enumerate(MON): CL.setdefault(chars(b),[]).append(i)
mval=lambda P: np.prod(P[:,None,:]**MON[None],axis=2)
def momenta(extra=3,seed=5):         # real null momenta (y timelike, s timelike)
    n=max(map(len,CL.values()))+extra; rng=np.random.default_rng(seed); best=None
    for _ in range(400):
        P=rng.normal(size=(n,6)); P[:,2]*=.5; q=P[:,1]**2-P[:,2]**2+P[:,3]**2+P[:,4]**2+P[:,5]**2
        if (q<=0).any(): continue
        P[:,0]=np.sign(P[:,0])*q**.5; P/=np.linalg.norm(P,axis=1)[:,None]; V=mval(P); co=max(np.linalg.cond(V[:,c]) for c in CL.values())
        if best is None or co<best[0]: best=(co,P)
    return best
def up(P6): p=np.zeros(11); p[[0,1,2,3,10]]=P6[[0,1,2,3,5]]; p[4]=p[5]=P6[4]/2**.5; return p
class Point:
    def __init__(s,ps,verbose=True,tonly=False,extra=3):
        t0=time.time(); Ni,c=bg(ps); f=Flow(Ni,c,N=16,k2=-1.,verbose=False); F=Fields(f); s.F=F; W=sdet10(F); Phi=mp(F.e,[120],[0],[1.],1); s.W12=dens_(prod(W,Phi,one,16)).astype(complex); s.X={}
        for m in (0,3):
            for a in (0,1,2,3,4,5,10):
                x=mp(F.e,[m*11+a],[0],[1.],1); x.pop(0,None); s.X[m,a]=dens_(x) if x else None
        t1=time.time(); S=TF(F); co,P=momenta(extra); s.P=P; s.T=[]; s.TZ=[]; fn=HERE+'/build/ins_'+'_'.join('%.9f'%ps.get(a,0.) for a in (3,0,2,4,5,6,7,8,9))+'.npz'
        if os.path.exists(fn): D=np.load(fn); s.P,s.T,s.TZ=D['P'],D['T'],D['TZ']; P=P[:0]
        for q in P:
            S.setp(up(q)); T=dens_(S.T()); z=S.Z(S.vel()); s.T.append(T); s.TZ.append(T-sum(dens_(v) for v in z.values()))
            if verbose and len(s.T)==1: print('   fields %.0f s, first momentum %.0f s, %d momenta, condition %.0f'%(t1-t0,time.time()-t1,len(P),co),flush=True)
        s.S=S; s.T=np.array(s.T); s.TZ=np.array(s.TZ); np.savez(fn,P=s.P,T=s.T,TZ=s.TZ); s.t=(t1-t0,time.time()-t1)
    def free(s): s.S=None; s.F=None
def nodes_(du,dr,z2,nt=7,nc=7,nu=7,nv=4):
    """P (upper components y,r,s,M,rho,w ; complex), weights for int_{S^9} p_w^-8 ; z2=z^2"""
    k=(1+z2)**.5; Kh=np.array([1j*z2**.5,1.])/k; Nh=np.array([Kh[1],Kh[0]])           # (y,M)
    th=(np.arange(nt)+.5)*np.pi/nt; t=(1-np.cos(th))/2*.96+.02                          # zeta^2
    A=np.array([t**j for j in range(7)]); mom=np.array([Beta_(j-3.5,4.5) for j in range(7)]); w0=np.linalg.lstsq(A,mom,rcond=None)[0]
    c,wc=roots_jacobi(nc,3.,3.);u,wu=roots_jacobi(nu,2.5,2.5); vol=lambda d:2*pi**((d+1)/2)/gamma((d+1)/2); y,wy=roots_jacobi(nv,(du-2)/2,(dr-2)/2); P=[];W=[]
    for tt,wt in zip(t,w0):
        R=(1-tt)**.5
        for ci,w1 in zip(c,wc):
            a1=(1-ci*ci)**.5
            for ui,w2 in zip(u,wu):
                a2=(1-ui*ui)**.5
                for yi,w3 in zip(y,wy):
                    v=((1+yi)/2)**.5; vs=((1-yi)/2)**.5
                    P.append([1j*Kh[0]+1j*R*ci*Nh[0],R*a1*ui,1j*R*a1*a2*vs,1j*Kh[1]+1j*R*ci*Nh[1],R*a1*a2*v,tt**.5]); W.append(wt*w1*w2*w3*2**(-(du-2)/2-(dr-2)/2-2)*vol(dr-1)*vol(du-1))
    return np.array(P),np.array(W),Kh
def Beta_(a,b): return gamma(a)*gamma(b)/gamma(a+b)
CF8=np.array([1j**n*gamma(n+5)/factorial(n) for n in range(9)],complex)
def density(pt,du,dr,z2,pool,**kw):   # f(z)(1+z^2)^(17/2) for T-Z and T alone
    P,W,Kh=nodes_(du,dr,z2,**kw); assert np.abs(-P[:,0]**2+P[:,1]**2-P[:,2]**2+P[:,3]**2+P[:,4]**2+P[:,5]**2).max()<1e-12
    low=np.stack([-P[:,0],P[:,1],-P[:,2],P[:,3],P[:,4]/2**.5,P[:,4]/2**.5,P[:,5]],1); B=np.zeros((7,65536),complex)
    for j,a in enumerate((0,1,2,3,4,5,10)):
        for m,kh in ((0,Kh[0]),(3,Kh[1])):
            if pt.X[m,a] is not None: B[j]+=kh*pt.X[m,a]
    def one_(i): q=np.ascontiguousarray(low[i]@B); R=np.zeros(65536,complex); tmp=np.zeros(65536,complex); L.horner(q.ctypes.data,CF8.ctypes.data,R.ctypes.data,tmp.ctypes.data); return R
    Pb=mval(P)*W[:,None]; U=np.zeros((len(MON),65536),complex)
    for s in range(0,len(P),196): Rb=np.array(list(pool.map(one_,range(s,min(s+196,len(P)))))); U+=Pb[s:s+196].T@Rb
    def two(i): o=np.zeros(65536,complex); u=np.ascontiguousarray(U[i]); L.mul(pt.W12.ctypes.data,u.ctypes.data,o.ctypes.data,16); return project(o,MON[i])
    Y=np.array(list(pool.map(two,range(len(MON))))); Yc=Y[:,CO]*SG[CO][None]; V=mval(pt.P); out=[]; err=0
    for T in (pt.TZ,pt.T):
        Gm=T@Yc.T; v=0                # (momentum, beta)
        for c in CL.values():
            sol,_,_,_=np.linalg.lstsq(V[:,c],Gm[:,c],rcond=None); 
            if T is pt.TZ: err=max(err,np.abs(V[:,c]@sol-Gm[:,c]).max()/np.abs(Gm).max())
            v+=np.trace(sol)
        out.append(v*.5*(2*pi)**-10*(4*pi)**5.5/(gamma(2.5)*32)*(1+z2)**6)
    return out[0],out[1],err
# |K|^5 f is a polynomial in y = z^2/(1+z^2) of degree <= 10 (T-Z: degree 4 in p, qhat^n with n<=8, each p containing i Khat; the covariant part has degree <= 6)
# nodes on a circle in the complex y plane (well conditioned; real nodes in (0,1) lose 7 digits: *_realnodes.out); the coefficient of y^11 must vanish
NC=12; RAD=.8; YN=RAD*np.exp(1j*np.pi*(2*np.arange(NC//2)+1)/NC)
def poly(ps,du,dr,verbose=True,extra=1,**kw):
    pt=Point(ps,verbose,extra=extra); pt.free(); t0=time.time(); r=[]
    with ThreadPoolExecutor(10) as pool:
        for y in YN:
            x=y/(1-y); d=density(pt,du,dr,x,pool,**kw); r.append([q/(1+x)**6 for q in d[:2]])
            if verbose: print('   y=%.4f%+.4fi  |K|^5 f: T-Z %s  T %s  momentum fit %.0e  %.0f s'%(y.real,y.imag,np.round(r[-1][0],6),np.round(r[-1][1],6),d[2],time.time()-t0),flush=True)
    r=np.array(r); o=[]
    for v in r.T: c=np.array([2*(v*YN**-j).real.sum()/NC for j in range(NC)]); o.append((c[:11],abs(c[11])/np.abs(c).max()))
    return o,pt.t
def mell(c,sigma):                   # int_0^inf dz z^(sigma-1) (1+z^2)^(-5/2) sum_j c_j y^j, analytic continuation
    g=np.array([gamma(sigma/2+j)*gamma(2.5-sigma/2)/gamma(2.5+j) for j in range(len(c))]); return .5*(c*g).sum(),.5*np.abs(c*g).max()
