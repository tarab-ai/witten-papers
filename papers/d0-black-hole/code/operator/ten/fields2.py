# Context (true and complete): pure mathematics and mathematical physics.
# Second part of the superfields (Taylor order 0): fermionic components of the curvature, curvature R_{+a}, covariant derivatives of G and psi along p,
# legs along d Theta, superdeterminant, and the quartic form T(p). Conventions as in flow.py (k=1).
#  rho_{c,ab}(eps) = (k/2)(eps Gamma_b psi_ca - eps Gamma_a psi_cb - eps Gamma_c psi_ab),  S_ab(eps,E) = -k( eps Gamma_a t_b E - E Gamma_a t_b eps ).
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from flow import *
c1=lambda F:{d:cut(a,1) for d,a in F.items() if a is not None and len(a.mono)}
def prod(A,B,tr,N=16,lo=0):
    o={}
    for d in sorted({a+b for a in A for b in B}):
        if lo<=d<=N:
            x=bil(A,B,tr,d,1)
            if x is not None and len(x.mono): o[d]=x
    return o
def lin(*t):
    o={}
    for d in sorted({d for _,F in t for d in F}): 
        x=add(*[(c,F[d]) for c,F in t if d in F],nt=1)
        if len(x.mono): o[d]=x
    return o
def mp(F,ia,ic,cf,nc): o={d:lmap(a,np.asarray(ia),np.asarray(ic),np.asarray(cf,float),nc) for d,a in F.items()}; return {d:a for d,a in o.items() if len(a.mono)}
def reidx(F,sizes,spec,mats=None):      # permutation / contraction with constant matrices: spec 'abx->bax'
    a,b=spec.split('->'); g=np.indices([sizes[l] for l in a]).reshape(len(a),-1); v=dict(zip(a,g)); r=np.zeros(g.shape[1],int)
    for l in b: r=r*sizes[l]+v[l]
    return mp(F,np.arange(g.shape[1]),r,np.ones(g.shape[1]),int(np.prod([sizes[l] for l in b])))
def mx(F): return max([float(np.max(maxabs(a))) for a in F.values()] or [0.])
T_=lambda spec,const_=None,coef=1.,**kw:trip(spec,dict(SZ,**kw),const_,coef)
TR={}
def tr_(spec,const_=None,coef=1.,**kw):
    key=(spec,id(const_[0]) if const_ else None,coef,tuple(sorted(kw.items())))
    if key not in TR: TR[key]=T_(spec,const_,coef,**kw)
    return TR[key]
r3=dict(a=11,b=11,c=11,d=11,m=11,n=11,x=32)
class Fields:
    def __init__(s,f):
        s.f=f; s.N=f.N; s.e=c1(f.e); s.fi=c1(f.f); s.E=c1(f.E); s.Om=c1(f.Om); s.S=c1(f.S); s.G=c1(f.G); s.psi=c1(f.psi); s.tm=c1(f.tm); s.Th=f.Th
        s.CGt=None
    # Z_{b;ca} = eps Gamma_b psi_ca  -> rho_{c,ab}
    def rho(s,eps,leg=''):      # eps has components (leg,x); result (leg,c,a,b)
        L=leg; Z=prod(eps,s.psi,tr_('%sx,cay->%sbca'%(L,L),(CG,'bxy')),s.N); n=11 if L else 1; g=np.indices((n,11,11,11)).reshape(4,-1); l,b,c,a=g; I=lambda l,c,a,b:((l*11+c)*11+a)*11+b; i=np.arange(g.shape[1])
        return mp(Z,np.tile(i,3),np.concatenate([I(l,c,a,b),I(l,c,b,a),I(l,b,c,a)]),np.concatenate([.5*k+0*i,-.5*k+0*i,-.5*k+0*i]),n*1331)
    def Sb(s,eps,E,l1='',l2=''): # S_ab(eps_l1, E_l2) -> (l1,l2,a,b); eps,E odd with components (leg,x)
        tE=prod(s.tm,E,tr_('bxy,%sy->%sbx'%(l2,l2)),s.N); te=prod(s.tm,eps,tr_('bxy,%sy->%sbx'%(l1,l1)),s.N)
        A=prod(eps,tE,tr_('%sx,%sby->%s%sab'%(l1,l2,l1,l2),(CG,'axy'),-k),s.N); B=prod(E,te,tr_('%sx,%sby->%s%sab'%(l2,l1,l1,l2),(CG,'axy'),k),s.N); return lin((1,A),(1,B))
    def dG(s,eps,leg=''):       # 6 k2 eps Gamma_[ab psi_cd] -> (leg,quad)
        t=s.f.t['TP']; n=11 if leg else 1
        if leg:
            key='TPleg'
            if key not in TR: TR[key]=Trip(n*330,np.concatenate([l*32+t.ia for l in range(n)]),np.tile(t.ib,n),np.concatenate([l*330+np.repeat(np.arange(330),np.diff(t.ptr)) for l in range(n)]),np.tile(t.cf,n))
            t=TR[key]
        o=prod(eps,s.psi,t,s.N); return {d:Sp(a.nc,a.ptr,a.mono,a.val*s.f.k2) for d,a in o.items()}
    def thlegs(s):              # legs along d Theta^mu : E_mu (16,32) even, e_mu (16,11) odd, Om_mu (16,121) odd
        U=s.f.U; E={0:const(U.T.copy(),1)}; e={}; Om={}; Th=s.Th; ctg=s.ctg(); N=s.N
        rh=s.rho(Th)            # (c,a,b)
        for n in range(1,N+1):
            if n%2:
                x=bil(Th,E,tr_('x,uy->ua',(CGu,'axy'),-k),n,1); e[n]=Sp(x.nc,x.ptr,x.mono,x.val/(n+1)) if x is not None else None
                if e[n] is None or not len(e[n].mono): e.pop(n)
                a=bil(e,rh,tr_('uc,cab->uab'),n,1); b=bil(s.Tct,E,tr_('abx,ux->uab'),n,1); x=add((1,a),(1,b),nt=1) if (a is not None or b is not None) else None
                if x is not None and len(x.mono): Om[n]=Sp(x.nc,x.ptr,x.mono,x.val/(n+1))
            else:
                M=lmap(Om[n-1],*s.omu(),16*1024) if n-1 in Om else None; a=bil({n-1:M},Th,tr_('uxy,y->ux'),n,1) if M is not None else None
                b=bil(e,s.tTh,tr_('ua,ax->ux'),n,1); x=add((1,a),(1,b),nt=1) if (a is not None or b is not None) else None
                if x is not None and len(x.mono): E[n]=Sp(x.nc,x.ptr,x.mono,x.val/(n+1))
        return E,e,Om
    def omu(s):
        A,B,X,Y=np.nonzero(G2u); u=np.arange(16)[:,None]; return (u*121+A*11+B).ravel(),(u*1024+X*32+Y).ravel(),np.tile(.25*G2u[A,B,X,Y],16)
    def ctg(s):                 # Tct_{ab,x}: k Theta [ (C Gamma_a t_b) + transpose ]_{.x} ; tTh = t_a Theta
        s.tTh=prod(s.tm,s.Th,tr_('axy,y->ax'),s.N)
        # E (C Gamma_a t_b) Theta = E^x (CG_a)_{xy} (t_b Theta)^y
        A=mp(s.tTh,*s._cg(),121*32)
        # Theta (C Gamma_a t_b) E = (Theta C Gamma_a)_y t_b^y_x E^x
        Q=prod(s.Th,{0:const(CG.transpose(0,1,2),1)},tr_('x,axy->ay'),s.N); B=prod(Q,s.tm,tr_('ay,byx->abx'),s.N); s.Tct=lin((k,A),(k,B)); return s.Tct
    def _cg(s):
        A,X,Y=np.nonzero(CG); b=np.arange(11)[:,None]; return (b*32+Y).ravel(),((A*11+b)*32+X).ravel(),np.tile(CG[A,X,Y],11)
def eye(n): return {0:const(np.eye(n),1)}
def logdet(M,n,N=16):           # M = 1 + nilpotent, (n,n) even
    m=lin((1,M),(-1,eye(n))); t=tr_('ab,bc->ac',a=n,b=n,c=n); P=m; o=[]; i=np.arange(n)*(n+1); j=1; 
    while P:
        o.append(((-1)**(j+1)/j,mp(P,i,0*i,np.ones(n),1))); P=prod(P,m,t,N); j+=1
    return lin(*o) if o else {}
def inv(M,n,N=16):
    m=lin((-1,M),(1,eye(n))); t=tr_('ab,bc->ac',a=n,b=n,c=n); P=m; o=[(1,eye(n))]
    while P: o.append((1,P)); P=prod(P,m,t,N)
    return lin(*o)
one=Trip(1,np.zeros(1,int),np.zeros(1,int),np.zeros(1,int),np.ones(1))
def expo(L,N=16):
    P={0:const(np.ones((1,1)),1)}; o=[(1,P)]; j=1
    while True:
        P=prod(P,L,one,N); P={d:Sp(1,a.ptr,a.mono,a.val/j) for d,a in P.items()}; j+=1
        if not P: break
        o.append((1,P))
    return lin(*o)
def sdet10(F):                  # det(e - E D^-1 C)/det D for the ten directions 0..9 and the chiral spinor components
    E,e,Om=F.thlegs(); F.Em,F.em=E,e; U=F.f.U; pos=[int(np.nonzero(U[:,u])[0][0]) for u in range(16)]; w=[U[pos[u],u] for u in range(16)]
    u=np.arange(16); g=np.indices((16,16)).reshape(2,-1); D=mp(E,g[0]*32+np.array(pos)[g[1]],g[0]*16+g[1],1/np.array(w)[g[1]],256)
    g=np.indices((10,16)).reshape(2,-1); B=mp(F.E,g[0]*32+np.array(pos)[g[1]],g[0]*16+g[1],1/np.array(w)[g[1]],160)
    g=np.indices((16,10)).reshape(2,-1); Ce=mp(e,g[0]*11+g[1],g[0]*10+g[1],np.ones(160),160); g=np.indices((10,10)).reshape(2,-1); A=mp(F.e,g[0]*11+g[1],g[0]*10+g[1],np.ones(100),100)
    Di=inv(D,16,F.N); X=prod(prod(B,Di,tr_('au,uv->av',a=10),F.N),Ce,tr_('av,vb->ab',a=10,b=10),F.N)
    return expo(lin((1,logdet(lin((1,A),(-1,X)),10,F.N)),(-1,logdet(D,16,F.N))),F.N)
