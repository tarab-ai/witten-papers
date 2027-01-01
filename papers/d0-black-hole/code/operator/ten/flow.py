# Context (true and complete): pure mathematics and mathematical physics.
# Superfields of 11d supergravity in normal coordinates around a Ricci-flat homogeneous-times-radial background with zero four-form, Theta in the
# chiral gauge Gamma_w Theta = Theta (SO(10) covariant, 16 components). Bosonic legs m=0..10 in the background frame.
#  n E^(n)   = [(1/4) Om_m.Gamma Theta + e_m^a t_a Theta]^(n),     n e^(n) = k [Thetabar Gamma^a E_m]^(n),
#  Om from  d e^a + Om^a_b e^b = (k/2) Ebar Gamma^a E,             n G^(n) = 6 k2 [Thetabar Gamma_[ab psi_cd]]^(n),
#  psi_ab from  2 (D + t)_[m E_n] = e_m^a e_n^b psi_ab,            t_a = (1/288)(Gamma_a^{bcde} - 8 delta_a^b Gamma^{cde}) G_bcde.
import sys,time,itertools; sys.path.insert(0,__file__.rsplit('/',1)[0])
import numpy as np
from sfield import *; import gammas as gm
k=1.; SZ=dict(m=11,n=11,p=11,q=11,a=11,b=11,c=11,d=11,e=11,x=32,y=32,z=32,u=16,v=16)
G,C,ieta,eta=gm.G,gm.C,gm.ieta,gm.eta; Gu=np.einsum('ab,bxy->axy',ieta,G); cln=lambda T:np.where(np.abs(T)>1e-13*np.abs(T).max(),T,0.)
CGu=cln(np.einsum('xz,azy->axy',C,Gu)); CG=cln(np.einsum('xz,azy->axy',C,G))
g2=gm.asym(2); G2=np.zeros((11,11,32,32))
for (a,b),M in g2.items(): G2[a,b]=M;G2[b,a]=-M
G2=cln(G2); G2u=cln(np.einsum('ac,bd,cdxy->abxy',ieta,ieta,G2)); CG2=cln(np.einsum('xz,abzy->abxy',C,G2))
quad=list(itertools.combinations(range(11),4)); qi={q:i for i,q in enumerate(quad)}
def perm4():   # (a,b,c,d) -> (index, sign)
    o={}
    for q in quad:
        for p in itertools.permutations(range(4)): o[tuple(q[i] for i in p)]=(qi[q],round(np.linalg.det(np.eye(4)[list(p)])))
    return o
P4=perm4()
def tmatrix():  # t_a as linear map from G_quad to (a,x,y); lower indices of G, Gamma with upper indices: use ordered combos of upper-index gammas
    g3=gm.asym(3); g5=gm.asym(5); up=ieta      # raise all indices: in the null basis raising = permutation of labels (times +-1)
    r=[(int(np.nonzero(up[a])[0][0]),up[a][np.nonzero(up[a])[0][0]]) for a in range(11)]
    def gu(dic,t):
        s=1.;l=[]
        for a in t: l.append(r[a][0]); s*=r[a][1]
        if len(set(l))<len(l): return None
        o=sorted(range(len(l)),key=lambda i:l[i]); return s*round(np.linalg.det(np.eye(len(l))[o]))*dic[tuple(l[i] for i in o)]
    ia=[];ic=[];cf=[]
    for i,q in enumerate(quad):
        for a in range(11):
            M=0.
            # Gamma_a^{bcde}: lower a = eta_{aa'} upper a'
            a1=int(np.nonzero(eta[a])[0][0]); x=gu(g5,(a1,)+q)
            if x is not None: M=M+24*eta[a,a1]*x
            if a in q:
                j=q.index(a); M=M-8*6*(-1)**j*gu(g3,tuple(z for z in q if z!=a))
            if np.ndim(M):
                M=cln(M/288); X,Y=np.nonzero(M); ia+=[i]*len(X); ic+=list(a*1024+X*32+Y); cf+=list(M[X,Y])
    return np.array(ia),np.array(ic),np.array(cf)
TM=tmatrix()
OG=(lambda nz:(nz[0],nz))(None) if False else None
def omega_map():   # Om_{m,ab} (all a,b) -> (1/4) Om_{m,ab} Gamma^ab  (m,x,y)
    A,B,X,Y=np.nonzero(G2u); ia=[];ic=[];cf=[]
    for m in range(11): ia.append(m*121+A*11+B); ic.append(m*1024+X*32+Y); cf.append(.25*G2u[A,B,X,Y])
    return tuple(np.concatenate(z) for z in (ia,ic,cf))
OM=omega_map()
class Flow:
    def __init__(s,Ninv,cst,theta=None,N=16,k2=1.,nt0=11,verbose=True):
        """Ninv: Taylor of 1/N (frame derivative e_1 = Ninv d_r); cst[p,m,n,:]: d sigma^p = -(1/2) c^p_mn sigma^m sigma^n."""
        s.k2=k2; s.N=N; U=theta if theta is not None else np.eye(32)[:, [i for i in range(32) if G[10][i,i]>0]]; s.U=U
        c=[];mo=[];va=[]
        for x,A in zip(*np.nonzero(U)): c.append(x);mo.append(1<<A);va.append([U[x,A]])
        s.Th={1:build(32,np.array(c),np.array(mo,np.uint16),np.array(va))}
        s.Ni={0:const(np.asarray(Ninv)[None,:],nt0)}; s.c={0:const(cst,nt0)}
        s.L=lambda d,base:base+(N-d)//2+ (1 if (N-d)%2 and False else 0)
        s.e={0:const(np.eye(11),1)}; s.e[0]=Sp(121,s.e[0].ptr,s.e[0].mono,np.pad(s.e[0].val,((0,0),(0,nt0-1)))); s.f={0:s.e[0]}
        s.E={};s.Om={};s.G={};s.psi={};s.M={};s.S={};s.tm={}
        t=s.t={}
        t['eE']=trip('mp,nx->mnpx',SZ) if False else None
        t['f2']=trip('am,mn->an',SZ); t['dEE']=trip('mx,ny->mna',SZ,(CGu,'axy')); t['sc']=trip('p,m->m',dict(p=1,m=1)); t['ce']=trip('pmn,pa->mna',SZ); t['cE']=trip('pmn,px->mnx',SZ); t['cO']=None
        t['fT1']=trip('bm,mna->bna',SZ); t['fT2']=trip('cn,bna->bca',SZ); t['eO']=trip('mc,cab->mab',SZ); t['et']=trip('ma,axy->mxy',SZ); t['MT']=trip('mxy,y->mx',SZ); t['TE']=trip('x,my->ma',SZ,(CGu,'axy'))
        t['ME']=trip('mxy,ny->mnx',SZ); t['fP1']=trip('bm,mnx->bnx',SZ); t['fP2']=trip('cn,bnx->bcx',SZ)
        ia=[];ib=[];ic=[];cf=[]           # Thetabar Gamma_[ab psi_cd] 6 -> ordered quadruple
        for i,q in enumerate(quad):
            for (j1,j2) in itertools.combinations(range(4),2):
                r=[z for z in range(4) if z not in (j1,j2)]; sg=round(np.linalg.det(np.eye(4)[[j1,j2]+r])); M=CG2[q[j1],q[j2]]; X,Y=np.nonzero(M)
                ia+=list(X); ib+=list((q[r[0]]*11+q[r[1]])*32+Y); ic+=[i]*len(X); cf+=list(sg*M[X,Y])
        t['TP']=Trip(330,np.array(ia),np.array(ib),np.array(ic),np.array(cf)); s.verbose=verbose
        s.run()
    def dr(s,A,d,nt):     # N^{-1} d_r on a field with any components
        if A is None: return None
        D=ddr(A); n=A.nc; return bil(s.Ni,{d:D},Trip(n,np.zeros(n,int),np.arange(n),np.arange(n),np.ones(n)),d,nt)
    def d1(s,A,d,nc,nt,tc):   # (dX)_{mn} = d_m X_n - d_n X_m - c^p_mn X_p ; X components (p,rest nc)
        D=s.dr(A[d],d,nt) if d in A and A[d] is not None else None; o=[]
        if D is not None and len(D.mono):
            n=np.arange(11*nc); mm,rr=n//nc,n%nc; r=1
            o+=[(1.,lmap(D,n,(r*11+mm)*nc+rr,np.ones(len(n)),121*nc)),(-1.,lmap(D,n,(mm*11+r)*nc+rr,np.ones(len(n)),121*nc))]
        o.append((-1.,bil(s.c,{d:A[d]} if d in A else {},tc,d,nt))); return add(*o) if any(x is not None for _,x in o) else None
    def omega(s,d,nt):
        t=s.t; tau=add((1.,s.d1(s.e,d,11,nt,t['ce'])),(-k,bil(s.E,s.E,t['dEE'],d,nt)),nt=nt); s.tau1=getattr(s,'tau1',{}); s.tau1[d]=tau
        y=bil(s.f,s.tau1,t['fT1'],d,nt); s.tau2=getattr(s,'tau2',{}); s.tau2[d]=y; z=bil(s.f,s.tau2,t['fT2'],d,nt)     # tau_bc^a
        if z is None: z=Sp(1331,np.zeros(1332,np.int64),np.zeros(0,np.uint16),np.zeros((0,nt)))
        # lower a : tau_{bc,a}; Om_{c,ab} = (tau_{ca,b} - tau_{cb,a} - tau_{ab,c})/2
        ia=[];ic=[];cf=[]
        for a in range(11):
            a1=int(np.nonzero(eta[a])[0][0]); w=eta[a,a1]
            for b_ in range(11):
                for c_ in range(11):
                    i=(b_*11+c_)*11+a1                       # tau_{b_ c_, a}
                    ia+=[i]*3; cf+=[.5*w,-.5*w,-.5*w]; ic+=[(b_*11+c_)*11+a,(b_*11+a)*11+c_,(a*11+b_)*11+c_]
        o=lmap(z,np.array(ia),np.array(ic),np.array(cf),1331); s.Ot=getattr(s,'Ot',{}); s.Ot[d]=o
        s.Om[d]=bil(s.e,s.Ot,t['eO'],d,nt); s.S[d]=lmap(s.Om[d],*OM,11*1024)
    def run(s):
        t=s.t; N=s.N; eb=[a for a in range(11)]
        s.omega(0,2+N//2); s.M[0]=s.S[0]
        for n in range(1,N+1):
            t0=time.time()
            if n%2:
                nt=3+(N-n)//2 if n<N else 3
                nt=3+(N-n)//2
                x=bil(s.M,s.Th,t['MT'],n,nt); s.E[n]=Sp(x.nc,x.ptr,x.mono,x.val/n); np_=nt-1
                dE=s.d1(s.E,n,32,np_,t['cE']); ME=bil(s.M,s.E,t['ME'],n,np_)
                i=np.arange(121*32); sw=((i//32%11)*11+i//32//11)*32+i%32
                ME=add((1.,ME),(-1.,lmap(ME,i,sw,np.ones(len(i)),121*32))) if ME is not None else None
                s.Z=getattr(s,'Z',{}); s.Z[n]=add((1.,dE),(1.,ME),nt=np_); s.Y=getattr(s,'Y',{}); s.Y[n]=bil(s.f,s.Z,t['fP1'],n,np_); s.psi[n]=bil(s.f,s.Y,t['fP2'],n,np_)
            else:
                nt=3+(N-n)//2; x=bil(s.Th,s.E,t['TE'],n,nt); s.e[n]=Sp(x.nc,x.ptr,x.mono,x.val*k/n)
                F=add(*[(-1.,bil({a:s.e[a]},{n-a:s.f[n-a]},t['f2'],n,nt)) for a in range(2,n+1,2)]); s.f[n]=F
                x=bil(s.Th,s.psi,t['TP'],n,nt-1); s.G[n]=Sp(x.nc,x.ptr,x.mono,x.val*s.k2/n) if x is not None else None
                s.omega(n,nt-1); s.tm[n]=lmap(s.G[n],*TM,11*1024); s.M[n]=add((1.,s.S[n]),(1.,bil(s.e,s.tm,t['et'],n,nt-1)),nt=nt-1)
            if s.verbose: print('   degree %d: entries E/e %d  psi/G %d   %.1f s'%(n,len((s.E if n%2 else s.e)[n].mono),len((s.psi if n%2 else s.G)[n].mono) if (s.psi if n%2 else s.G)[n] is not None else 0,time.time()-t0),flush=True)
def background(x,m,ORD):
    """Schwarzschild_{m+2} x flat: h=1-x/r^(m-1) at r=1; sphere of curvature +1 as de Sitter frame (y timelike). m odd: direction 3 (s) is flat; m even: s on the sphere."""
    pw=lambda p:np.array([np.prod([(p-i)/(i+1) for i in range(j)]) if j else 1. for j in range(ORD)])
    def mul(a,b): o=np.zeros(ORD); [o.__setitem__(slice(i,None),o[i:]+a[i]*b[:ORD-i]) for i in range(ORD)]; return o
    h=-x*pw(-(m-1.)); h[0]+=1; sh=np.zeros(ORD); sh[0]=h[0]**.5
    for n in range(1,ORD): sh[n]=(h[n]-sum(sh[i]*sh[n-i] for i in range(1,n)))/(2*sh[0])
    ish=np.zeros(ORD); ish[0]=1/sh[0]
    for n in range(1,ORD): ish[n]=-sum(sh[i]*ish[n-i] for i in range(1,n+1))/sh[0]
    d=lambda a:np.append(a[1:]*np.arange(1,ORD),0.)
    c=np.zeros((11,11,11,ORD)); dl=lambda a,ia_:mul(mul(d(a),ia_),sh)       # a'/(a N)
    def rad(p,H): c[p,1,p]-=H; c[p,p,1]+=H
    rad(0,dl(sh,ish)); H=mul(pw(-1.),sh); sph=[2]+([3] if m%2==0 else []); sph+=list(range(4,4+m-len(sph))); assert len(sph)==m and (len([p for p in sph if p>3])%2==0)
    for p in sph: rad(p,H)
    for p in sph[1:]: c[p,2,p]-=pw(-1.); c[p,p,2]+=pw(-1.)                   # d sigma^x = sigma^y sigma^x (frames r sigma)
    return sh,c,dict(sph=sph,h=h[0])
