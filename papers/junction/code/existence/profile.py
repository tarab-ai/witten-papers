# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS enclosure of the profile at infinity (proof2.md, Section 1).
Conformal factor of E -> S^2:  mc = 2 s(th)/(s(th-w0)+s(th+w0)),  w0 = (2 pi/3,0),
   s = sum_{m+n = 0 mod 3} eps e^{-(pi/(3 sqrt3)) |k|^2} e^{ik.th},  eps = 1 if k is in 2(root lattice), else -1.
Eigenvalue problem -Lap v = E mc^2 v, -Lap e^{ik.th} = kap0 |k|^2 e^{ik.th}, kap0 = 16 pi^2/(3 varpi^2), varpi = B(1/3,1/3), in the class of v:
characters m+n = 1 mod 3, v(rot th) = om v(th), v(sw th) = conj v(th).
Newton-Kantorovich in the algebra ||f|| = sum |f_k| e^{del|k|}; unknowns (v,E), normalisation v_(1,0) = 1.
Output: E, lam = -1/2 + sqrt(1/4+E), and ||v - v_centre|| ; the centre is stored in the scratch directory (argument 'save')."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
from wiener import *
def conformal(A):
    """s, H = s(.-w0)+s(.+w0), 1/H, mc, D = -i (s(.-w0)-s(.+w0)) as elements of the algebra"""
    M=A.M; root=(A.m+A.n)%3==0; al=iv.pi/(3*iv.sqrt(3)); tab={}
    c=np.zeros_like(A.w); r=np.zeros_like(A.w)
    for i,j in zip(*np.nonzero(root)):
        N=int(A.N[i,j])
        if N not in tab: tab[N]=ivd(iv.exp(-al*N))
        m,n=int(A.m[i,j]),int(A.n[i,j])                       # root lattice basis: k = p (1,-1) + q (1,2), k in 2 L iff p,q even
        q=(m+n)//3; p=m-q; e=1 if p%2==0 and q%2==0 else -1; c[i,j]=e*tab[N][0]; r[i,j]=tab[N][1]
    # outside the box: at most 8j points with max(|m|,|n|) = j, there |k|^2 >= (3/4) j^2 and |k| <= sqrt3 j
    tail=sum(8*j*float(mp.exp(-mp.pi/(3*mp.sqrt(3))*0.75*j*j+A.dele*1.7321*j)) for j in range(M+1,M+200))*1.01
    rad=((r*A.w).sum()+tail)*UP
    s=A(c,rad); cs=np.where(A.m%3==0,2.,-1.)                   # 2 cos(2 pi m/3)
    H=A(c*cs,2*rad); Hi=H.inv(); mc=(s*2.)*Hi
    s3,rs3=ivd(iv.sqrt(3)); sg=np.where(A.m%3==0,0.,np.where(A.m%3==1,-1.,1.)); D=A(c*sg*s3,(2*rad+(abs(c)*A.w).sum()*(rs3+4*U))*UP)
    return s,H,Hi,mc,D
def kappa0(): v=iv.gamma(iv.mpf(1)/3)**2/iv.gamma(iv.mpf(2)/3); return 16*iv.pi**2/(3*v*v)
rot=lambda k:(-k[1],k[0]-k[1])                                 # characters: |rot k| = |k|, m+n = 1 mod 3 is kept
sw=lambda k:(k[1],k[0])
def orbits(M,Nmax):
    """class of v: list of (N, [(k, phase)]), phase in {1,om,om^2}"""
    om=np.exp(2j*np.pi/3); seen=set(); out=[]
    for N in range(1,Nmax+1):
        for m in range(-M,M+1):
            for n in range(-M,M+1):
                k=(m,n)
                if m*m-m*n+n*n!=N or (m+n)%3!=1 or k in seen: continue
                yield_=[]; o=[k,rot(k),rot(rot(k))]; seen.update(o); out.append((N,o))
    return out
def solve(A,m2,Nmax=100,verbose=True,phase=1):
    """returns E (double), radius of E, v (element with its radius); class: characters m+n = 1 mod 3, v_(rot k) = om^phase v_k; smallest eigenvalue"""
    M=A.M; om=np.exp(2j*np.pi*phase/3); K0=kappa0(); k0,rk=ivd(K0); O=orbits(M,Nmax); n=len(O); assert O[0][0]==1 and (1,0) in O[0][1]
    O[0]=(1,[(1,0),rot((1,0)),rot(rot((1,0)))]); at=lambda k:(k[0]+M,k[1]+M); ph=(1,om,om**2)
    def emb(x):                                               # coefficients on orbits -> array (phases are doubles: error 4U relative, put into the radius)
        c=np.zeros_like(A.w,dtype=complex)
        for (N,o),a in zip(O,x):
            for k,p in zip(o,ph): c[at(k)]=a*p
        return c
    m2c=m2.c; Nv=np.array([o[0] for o in O],float); W=3*A.dele*0+3*np.exp(A.dele*np.sqrt(Nv))*UP
    # matrix of (m2 .) on the orbits (trial)
    B=np.zeros((n,n),complex)
    for b,(N,o) in enumerate(O):
        for k,p in zip(o,ph):
            for a,(N2,o2) in enumerate(O):
                d=(o2[0][0]-k[0],o2[0][1]-k[1])
                if max(abs(d[0]),abs(d[1]))<=M: B[a,b]+=m2c[at(d)]*p
    S=B/(k0*Nv[:,None]); w,V=np.linalg.eig(S); j=np.argmax(w.real); x=V[:,j]/V[0,j]; E=1/w[j].real
    for it in range(3):                                       # Newton for (E,x_2..)
        G=x-E*(S@x); J=np.eye(n,dtype=complex)-E*S; J[:,0]=-(S@x); dx=np.linalg.solve(J,G); E-=dx[0].real; dx[0]=0; x=x-dx
    J=np.eye(n,dtype=complex)-E*S; J[:,0]=-(S@x); Ai=np.linalg.inv(J)
    # --- rigorous part. slot 0 carries E with weight W[0]
    nA=max(1.,((abs(Ai)*W[:,None]).sum(0)/W).max())*UP         # ||A|| on the weighted l^1 space (columns)
    lapinv=np.where((A.m+A.n)%3==1,1/(k0*np.maximum(A.N,1)),0.); relk=(rk/k0+8*U)
    def SM(v):                                                # (-Lap)^{-1} (m2 v), v element with characters in the class
        p=m2*v; c=p.c*lapinv; return F(A,c,(p.rho/k0+(abs(c)*A.w).sum()*relk)*UP)
    def coords(c):                                            # orbit coordinates (average over the orbit), remainder norm outside Nmax
        a=np.array([sum(c[at(k)]*np.conj(p) for k,p in zip(o,ph))/3 for N,o in O]); r=c-emb(a); return a,(abs(r)*A.w).sum()*UP
    def applyA(e,sub=None):                                   # norm of A e (minus the unit vector sub)
        a,r=coords(e.c); y=Ai@a
        if sub is not None: y[sub]-=1
        rnd=(abs(Ai)@abs(a)*W).sum()*4*n*U
        return ((abs(y)*W).sum()+rnd+r+nA*e.rho)*UP
    v=A(emb(x),0.); v.rho=v.cnorm()*8*U
    SV=SM(v); res=v-SV*E; Y=applyA(res); Z=0.
    for b in range(n):
        if b==0: e=-SV; wt=W[0]                               # derivative with respect to E: unit vector of slot 0 has norm W[0]
        else:
            t=np.zeros(n); t[b]=1; e=A(emb(t),0.); e.rho=e.cnorm()*8*U; e=e-SM(e)*E; wt=W[b]
        Z=max(Z,applyA(e,b)/wt)
    # tail columns: |k|^2 > Nmax
    R0=np.sqrt(Nmax); a2=abs(m2c)*A.w; best=9.
    for J_ in range(1,int(R0)):
        ins=A.N<=J_*J_; best=min(best,(a2[ins].sum()/(k0*(R0-J_)**2)+(a2[~ins].sum()+m2.rho)/k0)*UP)
    Zt=nA*abs(E)*best*1.0001
    ZZ=max(Z,Zt); Z2=nA*m2.norm()/k0*1.0001/W[0]*UP            # |dE| = (slot norm)/W[0]
    disc=(1-ZZ)**2-4*Z2*Y; assert ZZ<1 and disc>0,(Z,Zt,Y,Z2)
    r=2*Y/(1-ZZ+np.sqrt(disc))*(1+1e-9); 
    if verbose: print('  orbits %d  ||A|| %.3f  Y %.2e  Z finite %.2e  Z tail %.3f  Z2 %.2f  radius %.2e'%(n,nA,Y,Z,Zt,Z2,r))
    return E,r/W[0]*UP,F(A,v.c,v.rho+r)
if __name__=='__main__':
    K0=kappa0(); print('kap0 =',K0)
    print('bounds from the Fourier modes: E1 >= kap0/4 = %.5f, E2 >= kap0 = %.5f'%(float(mp.mpf((K0/4).a)),float(mp.mpf(K0.a))))
    for M,d in ((34,.1),(40,.3)):
        A=Alg(M,d); s,H,Hi,mc,D=conformal(A); m2=mc*mc; print('M',M,'del',d,' ||m^2|| <= %.4f, radius %.1e'%(m2.norm(),m2.rho))
        E,rE,v=solve(A,m2,500); Ei=iv.mpf([E-rE,E+rE]); lam=iv.sqrt(iv.mpf(1)/4+Ei)-iv.mpf(1)/2
        print('  E = %.12f +- %.1e   lam in'%(E,rE),iv.nstr(lam,14),'  kappa in',iv.nstr((3*lam-1)/2,13),'  ||v|| <= %.4f'%v.norm())
    if 'save' in sys.argv: np.savez(__import__('os').environ.get('JSCR',str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/')+'profile.npz',v=v.c,rho=v.rho,E=E,rE=rE,m=mc.c,mrho=mc.rho,dele=d)
