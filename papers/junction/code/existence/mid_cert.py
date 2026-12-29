# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS certificate of the slice inequality of proof2.md, Section 3, on cells of t, for S (weight gam) and S' (weight -2-gam):
   (1/(1-kap)) [ 2<Zd,Ad>  - <g^{-1}Zd,Zd> - kap <g A d,A d> ] - <Z'd,d>  >=  ca a0 |grad d|^2 + cg <g d,d> + c0 |d|^2.
F, N, g, Z are explicit (doubles, cubic in t on every element); Z is exactly symmetric; Taylor-Fourier balls (tball.py) in the cell variable.
usage: python mid_cert.py  first_element last_element  cells_per_element  M  K1      (element -1 = the cone end t <= t0, one cell)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mid import *
CT=float(os.environ.get('CT','.04')); CLSS=[int(x) for x in os.environ.get('CLS','1,-1').split(',')];      # CT: the constants ca = cg = c0 ; CLS: the classes treated
KAP,CA,CG,C0,A0_=.1,CT,CT,CT,2/np.sqrt(3); KQ=40; KC=4     # KC: first element used; its left end is the end t0 of the cone part
gam0=lambda t:-.15+1.4*.5*(1-np.tanh((t+1)/2)); gamf=lambda t:-.15+(gam0(t)+.15)*(1-(lambda x:x**3*(10-15*x+6*x*x))(min(max(t-4.,0.),1.)))     # = -0.15 for t >= 5
J=np.array([[1,1/np.sqrt(3)],[0,2/np.sqrt(3)]])                # (m,n) = J kappa, |k|^2 = |kappa|^2
def opn(R): return np.sqrt(R.sum(-1).max(-1)*R.sum(-2).max(-1))*UP  # operator norm of a matrix with entries bounded by R >= 0 (last two axes)
def zmat(X,I=4,Jn=4): return np.zeros((I,Jn,X.P+1,X.n,X.n),complex)
def cell(D,Zn,k,u,hu,X):
    """all explicit elements on the cell and the operator; Zn = node values (g, {cls: (Z (2,4,4,..), Zs, gam)})"""
    if k>=0:
        o=op_from(*D.tm(D.F[3*k:3*k+4],k,u,hu,X),*D.tm(D.N[3*k:3*k+4],k,u,hu,X),D.KS,D.KN,X); sl4=slice(3*k,3*k+4); f=lambda Y:D.tm(Y[sl4],k,u,hu,X)
    else: o=operator_cone(D,X); f=lambda Y:cone_tm(Y,X)
    g,_=f(Zn['g'][:,None]); out={}
    for c in (1,-1):
        z=Zn[c]; Za,dZa=f(z['Z'][:,0]); Zb,dZb=f(z['Z'][:,1]); Zs,dZs=f(z['Zs']); gm,_=f(z['gam'][:,None]); out[c]=(Za,Zb,Zs,gm,dZa,dZb,dZs)
    return o,g,out
def cone_tm(Y,X):                                             # Y[0] at the cone, Y[1] at t0: value Y0 + sig (Y1-Y0), sig = e^{t-t0} = (1+tau)/2, d/dt = sig (Y1-Y0)
    d=Y[1]-Y[0]; return Data.pack([Y[0]+d/2,d/2],X),Data.pack([d/2,d/2],X)
def operator_cone(D,X):
    y,yt=cone_tm(D.Fc,X); n,nt=cone_tm(D.Nc,X); return op_from(y,yt,n,nt,D.KS,D.KN,X)
def op_from(y,yt,n,nt,KS,KN,X):
    dd=lambda m,al,K:(lambda e:Mat(X,e.c,e.rho+m.rho*K*1.16))(Mat(X,m.c,0.).d(al))
    Ft=y+yt; Fa,Fb=dd(y,0,KS),dd(y,1,KS); Sab,Sbt,Sta=S3b(Fa,Fb),S3b(Fb,Ft),S3b(Ft,Fa); nT=n.T
    M1=nT@(Sab@n); Ma=nT@(Sbt@n); Mb=nT@(Sta@n); M0=M1+nT@(Sab@nt)+nT@(Sbt@dd(n,0,KN))+nT@(Sta@dd(n,1,KN)); return solveA(dict(y=y,Ft=Ft,Fa=Fa,Fb=Fb,n=n,M1=M1),Ma,Mb,M0,(y,yt,n,nt,KS,KN))
def exact(m): c=(m.c+np.conj(m.c[...,::-1,::-1]))/2; return Mat(m.X,c,0.)
def solveA(o,Ma,Mb,M0,raw):
    """explicit polynomials A^ (rho = 0) for A = M1^{-1} M ; |A - A^| <= sup|M1^{-1}| sup|M1 A^ - M| =: del (operator norms, pointwise)"""
    M1=o['M1']; Xi,q=M1.inv(); Y=exact(Xi); assert q<1 or not Mat.strict; iv_=opn(Y.norm())/(1-q)*UP; o['q']=q; o['Y']=Y; o['del']=[]
    for nm,m in (('Aa',Ma),('Ab',Mb),('A0',M0)): A=exact(Y@m); A=exact(A-Y@(M1@A-m)); o[nm]=A      # one Newton correction (floating choice)
    if Mat.strict: r=residual([o[k] for k in ('Aa','Ab','A0')],raw); o['res']=r; o['del']=[iv_*x*UP for x in r]
    else: o['del']=[0,0,0]
    return o
def residual(A,raw):
    """sup over |tau| <= 1 and the torus of the operator norms of M1 A - M for the three pairs (A^a,Ma), (A^b,Mb), (A^0,M0).  F and N are trigonometric
    polynomials of degree da = 1.1548 K in each variable, A of degree X.M; so M1 A - M has degree D <= 2 (da(F) + da(N)) + X.M, and
    sup|f| <= max over the L x L grid / cos^2(pi D/L) (Ehlich-Zeller, one variable at a time)"""
    y,yt,n,nt,KS,KN=raw; X=y.X; f=lambda K:int(np.floor(1.1548*K)); D=2*(f(KS)+f(KN))+X.M; L=int(2.6*D)+1; CZ=1/np.cos(np.pi*D/L)**2*UP; best=[0.,0.,0.]; er=[0.,0.,0.]; ch=64
    ty,tyt,tn,tnt=[trim(m,f(K)) for m,K in ((y,KS),(yt,KS),(n,KN),(nt,KN))]; tA=[(a.c,a.rho) for a in A]
    for j0 in range(0,L,ch):
        cols=np.arange(j0,min(L,j0+ch)); v=lambda t,d=None:values(t[0],t[1],L,cols,d)
        Ft=v(ty)+v(tyt); Fa,Fb=v(ty,0),v(ty,1); N,Na,Nb,Nt=v(tn),v(tn,0),v(tn,1),v(tnt); S=[S3v(Fa,Fb),S3v(Fb,Ft),S3v(Ft,Fa)]; NT=N.T; H=[NT@s for s in S]
        M1=H[0]@N; M=[H[1]@N,H[2]@N,M1+H[0]@Nt+H[1]@Na+H[2]@Nb]
        for i in range(3):
            r=M1@v(tA[i])-M[i]; best[i]=np.maximum(best[i],r.mx); er[i]=np.maximum(er[i],r.err)
    return [opn(x.sum(-1)*CZ+e_*UP) for x,e_ in zip(best,er)]
def supq(g,gi):
    """sup |1 - g gi| (scalar functions, pointwise; grid values and Ehlich-Zeller)"""
    X=g.X; a=abs(g.c[0,0]).sum(0); d=max([0]+[int(X.ring[a>1e-13*a.max()].max())]); D=d+X.M; L=int(2.6*D)+1; b=e_=0.; low=(abs(g.c)*(X.ring>d)).sum((-1,-2,-3)); q=X.M-d; tg=(g.c[...,q:q+2*d+1,q:q+2*d+1],g.rho+low*UP)
    for j0 in range(0,L,64):
        cols=np.arange(j0,min(L,j0+64)); r=values(*tg,L,cols)@values(gi.c,gi.rho,L,cols); r=Val(np.concatenate([1-r.v[:,:,:1],-r.v[:,:,1:]],2),r.err+4*U); b=np.maximum(b,r.mx.sum(-1)); e_=np.maximum(e_,r.err)
    return float((b/np.cos(np.pi*D/L)**2+e_)[0,0]*UP)
def S3v(B,C):
    W=B@C.T; v=np.zeros((7,7)+W.v.shape[2:]); r=np.zeros((7,7))
    for i,j,k,l,g in NZ: v[l,i]+=g*W.v[j,k]; r[l,i]+=W.err[j,k]
    return Val(v,r*UP+8*U*abs(v).max(-1).sum(-1))
def qcoef(o,g,z,X,KZ):
    """balls of the coefficients P (2x2 of 4x4), b (2), e of the quadratic form Q (Q minus the right-hand side)"""
    Za,Zb,Zs,gm,dZa,dZb,dZs=z; f=1/(1-KAP); r=(lambda m,al:(lambda e:Mat(X,e.c,e.rho+m.rho*KZ*1.16))(Mat(X,m.c,0.).d(al)))
    Z0=Zs+(r(Za,0)+r(Zb,1)).scale(.5); dZ0=dZs+(r(dZa,0)+r(dZb,1)).scale(.5); gi,qg=g.inv(); gi=exact(gi); qg=min(supq(g,gi),(Mat.eye(X,1)-g@gi).norm()[0,0])      # both bounds are valid
    I=Mat.eye(X,4); gm1=Mat.eye(X,4,gm)-I; A=[o['Aa'],o['Ab'],o['A0']+gm1]; Z=[Za,Zb,Z0]; dZ=[dZa,dZb,dZ0]
    E=[(A[i].scale(2)-Z[i].mulf(gi)) for i in range(3)]; B=[A[i].mulf(g).scale(KAP) for i in range(3)]
    q=lambda i,j:(Z[i].T@E[j]-A[i].T@B[j]).scale(f)            # <Z_i . , (2A - g^{-1}Z)_j .> - kap <g A_i,A_j> , symmetrised in the assembly
    P=[[q(a,b) for b in (0,1)] for a in (0,1)]; b=[q(2,a)+q(a,2).T-dZ[a] for a in (0,1)]; e=q(2,2)-dZ0
    m=np.array([[1,-.5],[-.5,1]])*A0_*CA
    P=[[P[a][b]-I.scale(m[a][b]) for b in (0,1)] for a in (0,1)]; e=e-Mat.eye(X,4,g).scale(CG)-I.scale(C0)
    # exact null Lagrangian: for K antisymmetric (explicit)  int d_a d.K d_b d - d_b d.K d_a d  =  - int d.( d_a K d_b d - d_b K d_a d ) ; K = centre of the antisymmetric part
    c=(P[0][1].c-np.swapaxes(P[0][1].c,0,1)-P[1][0].c+np.swapaxes(P[1][0].c,0,1))/4; c=(c-np.swapaxes(c,0,1))/2*(X.N<=KQ*KQ); c=(c+np.conj(c[...,::-1,::-1]))/2; K=Mat(X,c,0.)
    P[0][1]=P[0][1]-K; P[1][0]=P[1][0]+K; b[1]=b[1]-K.d(0); b[0]=b[0]+K.d(1)
    # errors of A^ and of the polynomial for 1/g : |form error| <= x[0] |grad d|^2 + x[1] |grad d||d| + x[2] |d|^2 ;  |d_al d| <= (2/sqrt3)|grad d|
    # A - A^ = -M1^{-1} (M1 A^ - M), M1^{-1} = Y (1 - E)^{-1}, |E| <= q : in the form Z and g A^ occur only as Z^T Y, (g A^)^T Y
    n=lambda m:opn(m.norm()); h=1.1548; da=h*(o['del'][0]+o['del'][1]); d0=o['del'][2]; za,z0=h*(n(Za)+n(Zb)),n(Z0); gs=KAP*n(g); al=h*(n(A[0])+n(A[1])); a0_=n(A[2])
    # the density is g_ := 1/gi (gi explicit; positive, any measurable choice in t is allowed); |1 - g gi| <= qg pointwise gives g_ <= g/(1-qg), used in the terms kap <g_ A d,A d> and cg g_|d|^2
    w=2*gs*qg/(1-qg); wg=CG*n(g)*qg/(1-qg)
    if Mat.strict: Y=o['Y']; r_=[x/(1-o['q'])*UP for x in o['res']]; ra,r0=h*(r_[0]+r_[1]),r_[2]; zy=[n(z_.T@Y) for z_ in Z]; by=[n(b_.T@Y) for b_ in B]; za_,z0_,ba_,b0_=h*(zy[0]+zy[1]),zy[2],h*(by[0]+by[1]),by[2]
    else: ra=r0=za_=z0_=ba_=b0_=0.
    err=np.array([2*(za_+ba_)*ra+gs*da*da+w*(al+da)**2, 2*((za_+ba_)*r0+(z0_+b0_)*ra)+2*gs*da*d0+2*w*(al+da)*(a0_+d0), 2*(z0_+b0_)*r0+gs*d0*d0+w*(a0_+d0)**2+wg])*f*UP
    qcoef.parts=(2*(za_+ba_)*ra,gs*da*da,w*(al+da)**2, 2*(z0_+b0_)*r0,gs*d0*d0,w*(a0_+d0)**2, za_,ba_,z0_,b0_,n(gi),n(g),qg,al,a0_)
    return P,b,e,qg,err
def certify(X,P,b,e,err,L,R):
    """positivity of the form on the class; L: |k| <= K1, R: K1 < |k| <= K2.  returns (margin, tail numbers)"""
    K1,K2=L.K,R.K
    P=[[(P[a_][c_]+P[c_][a_].T).scale(.5) for c_ in (0,1)] for a_ in (0,1)]      # symmetrised: the cross terms of the form need (P^{ab} + (P^{ba})^T)/2 (correction E1)
    # orthonormal coordinates for the tail
    Pp=np.array([[sum(J[a,i]*J[c,j]*P[a][c].c for a in (0,1) for c in (0,1)) for j in (0,1)] for i in (0,1)])          # (2,2,4,4,P+1,n,n)
    rP=np.array([[sum(abs(J[a,i]*J[c,j])*P[a][c].rho for a in (0,1) for c in (0,1)) for j in (0,1)] for i in (0,1)])
    Pp=np.moveaxis(Pp,(0,2,1,3),(0,1,2,3)).reshape(8,8,X.P+1,X.n,X.n); rP=np.moveaxis(rP,(0,2,1,3),(0,1,2,3)).reshape(8,8)
    bp=np.concatenate([sum(J[a,i]*b[a].c for a in (0,1)) for i in (0,1)],1); rb=np.concatenate([sum(abs(J[a,i])*b[a].rho for a in (0,1)) for i in (0,1)],1)
    nr=lambda A:opn(np.moveaxis(abs(A),(0,1),(-2,-1)))
    # pointwise bounds of the tau^0 parts: values on a grid of spacing 2 pi/LG, plus half a spacing times the norm of the derivatives; the rest by norms
    LG=2*X.L; Eg=np.exp(2j*np.pi*(np.outer(np.arange(LG),X.r)%LG)/LG); gv=lambda c:(Eg@c@Eg.T).real; lip=lambda c:(nr(c)*(abs(X.m)+abs(X.k))).sum()*np.pi/LG*UP
    pv=np.moveaxis(gv(Pp[:,:,0]),(0,1),(-2,-1)); pv=(pv+np.swapaxes(pv,-1,-2))/2; bv=np.moveaxis(gv(bp[:,:,0]),(0,1),(-2,-1)); nP=nr(Pp); nb=np.sqrt((abs(bp)**2).sum((0,1)))*UP; ne=nr(e.c)
    t2=np.linalg.eigvalsh(pv).min()-err[0]-lip(Pp[:,:,0])-nP[1:].sum()*UP-opn(rP)-1e-9
    t1=np.sqrt(np.linalg.eigvalsh(bv@np.swapaxes(bv,-1,-2)).max())+(np.sqrt((abs(bp[:,:,0])**2).sum((0,1)))*(abs(X.m)+abs(X.k))).sum()*np.pi/LG*UP+nb[1:].sum()*UP+np.sqrt((rb**2).sum())*UP+1e-9+err[1]; t0=ne.sum()*UP+opn(e.rho)+err[2]
    N1=K1*K1+1; s_=np.sqrt(N1); tail=lambda N:(t2-t1/(2*s_))*N-t1*s_/2-t0;      # t1|grad h||h| <= (t1/2)(|grad h|^2/s + s|h|^2), s^2 = N1 (correction E2)
    assert t2>0 and tail(N1)>0 and 2*t2*np.sqrt(N1)>t1,('tail',t2,t1,t0,tail(N1))
    far=np.sqrt(X.N)>K2-K1; dc=((nP*far).sum()+(nb*far).sum()+(ne*far).sum())*UP                                       # coupling |k| <= K1 with |k'| > K2
    rho_=err.sum()+opn(rP)+np.sqrt((rb**2).sum())+opn(e.rho)+(nP[3:].sum()+nb[3:].sum()+ne[3:].sum())*UP     # powers tau^p, p > 2, by their norm
    wl=1/np.sqrt(1+L.N); wr=1/np.sqrt(tail(R.N)*(1-1e-9)); worst=9
    pw=lambda m,p:m.c[:,:,p] if p<=X.P else 0*m.c[:,:,0]
    co=[dict(P=[[pw(P[a][c],p) for c in (0,1)] for a in (0,1)],b=[pw(b[a],p) for a in (0,1)],e=pw(e,p)) for p in range(3)]
    QL=[assemble(X,c,L,L)*wl[:,None]*wl for c in co]; QR=[assemble(X,c,L,R)*wl[:,None]*wr for c in co]
    # the errors rho act also between L and R : |form error| <= rho_ |p|_1 |d|_1 ; ratio (1+N)/tail(N) is decreasing for N >= N1
    rat=(1+N1)/tail(N1); dcr=dc+rho_+1e-8
    for tau,s in (((-1,1),(1,1),(.5,0),(-.5,0)) if X.P else ((0,0),)):
        A=QL[0]+tau*QL[1]+s*QL[2]; A=(A+A.T)/2; C=QR[0]+tau*QR[1]+s*QR[2]; CC=C@C.T; n=len(A); ok=False; lo=-9.
        for th in (.25,.6,1.5):                               # 2 p.(C + D)h - tail |h|^2 <= (1+th)|C^T p|^2 + (1+1/th)|D^T p|^2
            S_=A-(1+th)*CC-(rho_+1e-8+(1+1/th)*dcr**2*rat)*np.eye(n); l_=np.linalg.eigvalsh(S_)[0]*.98
            if l_>lo: lo,S=l_,S_
        try: np.linalg.cholesky(S-lo*np.eye(n)); ok=lo>0
        except np.linalg.LinAlgError: ok=False
        assert ok,('low block',lo,rho_,dcr); lo-=4*n*(n+2)*U*(abs(np.diag(S)).max()+1); worst=min(worst,lo)
    return worst,(t2,t1,t0,tail(N1),rho_,dc)
def nodes(D,X0,KZ,tail_nodes=()):
    """floating choice of g, Z at all nodes; symmetrised to rounding by construction"""
    G=[];S={c:dict(Z=[],Zs=[],gam=[]) for c in (1,-1)}; m0=int(np.ceil(1.1548*KZ)); q=X0.M-m0; cut=slice(q,q+2*m0+1)
    ts=list(D.T)
    for i,t in enumerate([None]+ts):                          # None = cone
        if t is None: o=op_from(*[Data.pack([y],X0) for y in (D.Fc[0],0*D.Fc[0],D.Nc[0],0*D.Nc[0])],D.KS,D.KN,X0); gt=gamf(ts[3*KC])
        else:
            k=min(i-1,len(ts)-2)//3; u=D.xi[i-1-3*k]; o=operator(D,k,u,0.,X0); gt=gamf(t)
        for c in (1,-1):
            gam=gt if c==1 else -2-gt; g,Z,Zs=natural(o,X0,gam,KZ); S[c]['Z'].append(Z[...,cut,cut]); S[c]['Zs'].append(Zs[...,cut,cut]); x=np.zeros((1,2*m0+1,2*m0+1),complex); x[0,m0,m0]=gam; S[c]['gam'].append(x)
        G.append(g[...,cut,cut].reshape(1,2*m0+1,2*m0+1))
    out={'g':np.array(G)}
    for c in (1,-1): out[c]={a:np.array(b) for a,b in S[c].items()}
    # exact symmetry of Z: Z^al antisymmetric, Zs symmetric, real functions
    herm=lambda a:(a+np.conj(a[...,::-1,::-1]))/2
    out['g']=herm(out['g'])
    for c in (1,-1): z=herm(out[c]['Z']); out[c]['Z']=(z-np.swapaxes(z,2,3))/2; z=herm(out[c]['Zs']); out[c]['Zs']=(z+np.swapaxes(z,1,2))/2; out[c]['gam']=out[c]['gam'].real+0j
    return out
def load(name='mid_data.npz'):
    D=Data(name); herm=lambda a:(a+np.conj(a[...,::-1,::-1]))/2; D.F,D.N=herm(D.F),herm(D.N)
    if D.F.shape[-1]!=D.N.shape[-1]: return D                 # data of outer_frame.py (last elements only; no cone end)
    # the cone and its frame JR, JU, JW, d_h as exact trigonometric polynomials
    m0=(D.F.shape[-1]-1)//2; Fc=np.zeros((7,)+D.F.shape[-2:],complex); Nc=np.zeros((7,4)+D.F.shape[-2:],complex); s3=np.sqrt(3.)
    def put(T,j,z,k):                                         # component t_{j+1} += z e^{ik.th}
        a,b=m0+k[0],m0+k[1]; a_,b_=m0-k[0],m0-k[1]
        T[2*j][a,b]+=z/2; T[2*j][a_,b_]+=np.conj(z)/2; T[2*j+1][a,b]+=z/2j; T[2*j+1][a_,b_]+=-np.conj(z)/2j
    ch=[(1,0),(0,1),(-1,-1)]
    for j in range(3):
        put(Fc,j,1/s3,ch[j]); put(Nc[:,0],j,1j/s3,ch[j]); put(Nc[:,1],j,-[1,-1,0][j]/np.sqrt(2),ch[j]); put(Nc[:,2],j,-[1,1,-2][j]/np.sqrt(6),ch[j])
    Nc[6,3,m0,m0]=1; print('distance of N(t0), F(t0) to the cone frame: %.1e %.1e'%(abs(D.N[3*KC]-Nc).sum((-1,-2)).max(),abs(D.F[3*KC]-Fc).sum((-1,-2)).max()))
    D.Fc=np.array([Fc,D.F[3*KC]]); D.Nc=np.array([Nc,D.N[3*KC]]); return D
if __name__=='__main__':
    k0,k1,nc,M,K1=[int(x) for x in sys.argv[1:6]]; KZ=int(sys.argv[6]) if len(sys.argv)>6 else 20; name=sys.argv[7] if len(sys.argv)>7 else 'mid_data.npz'
    D=load(name); import pickle; fn=SCR+'nodes_%d_%s.pkl'%(KZ,name.split('.')[0])
    if os.path.exists(fn): Zn=pickle.load(open(fn,'rb'))
    elif os.environ.get('MAKE_NODES')!='1' or KZ>=40: sys.exit('mid_cert.py: %s is missing. A new choice of Z is written only on request (MAKE_NODES=1, KZ < 40; stage 4 of regenerate.sh); nodes_40_mid_final.pkl comes from outer_nodes.py (stage 7), nodes_40_mid_final2.pkl from outer_frame.py (stage 8).'%fn)
    else: t=time.time(); Mat.strict=False; Zn=nodes(D,Ctx(36,0),KZ); Mat.strict=True; pickle.dump(Zn,open(fn,'wb')); print('nodes %.0fs'%(time.time()-t))
    f2=SCR+'nodes_40_mid_final2.pkl'
    if name=='mid_final.npz' and KZ==40 and not os.path.exists(f2): print('WARNING: %s is missing, so the continuity of Z at t = 5.5 is NOT checked in this run'%f2)
    if name=='mid_final.npz' and KZ==40 and os.path.exists(f2):      # Z must be continuous at t = 5.5, where the second file begins: both files from the same run of stages 7 and 8
        Zm=pickle.load(open(f2,'rb')); i0=1+3*66; assert all(np.array_equal(Zn[c][a][i0],Zm[c][a][1]) for c in (1,-1) for a in ('Z','Zs','gam')) and np.array_equal(Zn['g'][i0],Zm['g'][1]),'Z jumps at t = 5.5: run outer_nodes.py and outer_frame.py again, both'; del Zm; print('Z, g at t = 5.5: equal bit by bit in the two files of nodes')
    jc=[0,1+3*KC]; Zc={'g':Zn['g'][jc]}; Z_={'g':Zn['g'][1:]}
    for c in (1,-1): Zc[c]={a:b[jc] for a,b in Zn[c].items()}; Z_[c]={a:b[1:] for a,b in Zn[c].items()}
    X=Ctx(M,int(os.environ.get('PT','2'))); K2=K1+int(os.environ.get('DK','12')); cl={c:(Cls(D.C,K1,c),Cls(D.C,K2,c,Kmin=K1)) for c in (1,-1)}
    for c in cl: cl[c][0].K=K1; cl[c][1].K=K2
    print('kap %.2f ca %.2f cg %.2f c0 %.2f  M %d K1 %d K2 %d  dims'%(KAP,CA,CG,C0,M,K1,K2),[(a.dim,b.dim) for a,b in cl.values()],flush=True); lowest=9
    for k in range(k0,k1+1):
        for j in range(nc if k>=0 else 1):
            tt=time.time(); u,hu=(j+.5)/nc,.5/nc
            if k>=0: o,g,z=cell(D,Z_,k,u,hu,X); ta,tb=D.ed[k]+(D.ed[k+1]-D.ed[k])*np.array([u-hu,u+hu])
            else: o,g,z=cell(D,Zc,-1,0,0,X); ta,tb=-np.inf,D.ed[KC]
            res=[]
            for c in CLSS:
                try: P,b,e,qg,err=qcoef(o,g,z[c],X,KZ); r=certify(X,P,b,e,err,*cl[c]); res.append(r); lowest=min(lowest,r[0])
                except AssertionError as ex: res.append((float('nan'),ex.args[0])); lowest=float('nan')
            f=lambda r:'%.4f (tail %s)'%(r[0],' '.join('%.2g'%x for x in r[1]) if isinstance(r[1][0],float) else r[1])
            print('t in [%.4f,%.4f] inv %.0e/%.0e S: %s  S\': %s  %.1fs'%(ta,tb,o['q'],qg if res else 0,f(res[0]) if 1 in CLSS else '-',f(res[-1]) if -1 in CLSS else '-',time.time()-tt),flush=True)
    print('elements %d..%d: smallest certified margin %s'%(k0,k1,lowest))
