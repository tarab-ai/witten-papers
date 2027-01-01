# Context (true and complete): pure mathematics and mathematical physics.
# (1) reflection w->-w: E_i has chirality +, E_w and no E_i chirality -, e_i^w=e_w^i=0, G_ijkl=0, also for the legs d Theta. (2) rules of t_invariant.py in 11d form for eps = pslash eta/2.
# (3) parity selection rules of the stored moments of T.
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from tform import *
m=int(sys.argv[1]); N=int(sys.argv[2]); Ni,c,inf=background(.4,m,11); f=Flow(Ni,c,N=N,k2=-1.,verbose=False); F=Fields(f); S=TF(F)
W=np.diag(G[10]); assert np.allclose(G[10],np.diag(W)); W=W.round()
sel=lambda X,mask: max([float(np.abs(a.val[mask[a.comp()]]).max()) if mask[a.comp()].any() else 0. for a in X.values()] or [0.])
i=np.arange(11*32); print('E_i chirality -: %.1e   E_w chirality +: %.1e   E_w chirality -: %.1e'%(sel(F.E,(i//32<10)&(W[i%32]<0)),sel(F.E,(i//32==10)&(W[i%32]>0)),sel(F.E,(i//32==10)&(W[i%32]<0))))
i=np.arange(121); print('e_i^w, e_w^i: %.1e'%sel(F.e,((i//11==10)!=(i%11==10)))); q=np.array([10 in t for t in quad]); print('G_ijkl %.1e  G_wijk %.1e'%(sel(F.G,~q),sel(F.G,q)))
E,e,Om=F.thlegs(); i=np.arange(16*32); print('E_u chirality - : %.1e'%sel(E,W[i%32]<0),' e_u^w: %.1e'%sel(e,np.arange(176)%11==10))
p=np.zeros(11); p[0]=.5;p[1]=.7;p[10]=.9; p[3]=.4*(m%2); p[2]=(-p[0]**2+p[1]**2+p[3]**2+p[10]**2)**.5; S.setp(p); rng=np.random.default_rng(1); et=rng.normal(size=32); eta_={0:const(et,1)}; ep={0:const(S.ps@et/2,1)}
pl=p*np.diag(eta) if np.allclose(eta,np.diag(np.diag(eta))) else eta@p
# G rule
d=pcon(mp(F.dG(ep),*QF,14641),p,1331); a_,b_,X,Y=np.nonzero(G2); CP=S.Cps; Q=np.einsum('x,xy,abyz->abz',et,CP,G2); Z0={0:const(Q,1)}; A=prod(Z0,S.psp,tr_('abx,cx->abc',coef=.5*k),N); R=lin((1,A),(1,reidx(A,SZ,'abc->bca')),(1,reidx(A,SZ,'abc->cab')))
# compare only components contracted with vectors orthogonal to p (the others never enter T)
u_,s_,vt=np.linalg.svd(p@eta[None].reshape(11,11)[None].reshape(11,11)[None][0][None] if False else (p@eta)[None]); n=vt[1:]            # 10 vectors n^a with p.n=0
def tr3(F_):                # contract three lower indices with n
    for pos in range(3): F_=prod({0:const(n,1)},F_,tr_(['ia,abc->ibc','jb,ibc->ijc','kc,ijc->ijk'][pos],**[dict(i=10),dict(i=10,j=10),dict(i=10,j=10,k=10)][pos]),N)
    return F_
def deg(F_): return {d:float('%.1e'%mx({d:a})) for d,a in F_.items()}
dt,Rt=tr3(d),tr3(R); print('dG_+ijk transverse',deg(dt)); print('   minus rule',deg(lin((1,dt),(-1,Rt)))); print('   plus rule ',deg(lin((1,dt),(1,Rt))))
# psi rule: pslash d psi_i = pslash [ -1/2 H_ij Gamma_j + D_+t_i - Gslash t_i/24 - t_i Gslash/72 ] eta , t_i = (-Gamma_i^jkl G_jkl + 6 G_ijk Gamma^jk)/72, all with G=G_+
tr1=lambda F_:prod({0:const(n,1)},F_,tr_('ib,bx->ix',i=10),N); D=S.Deps(ep); l=tr1(mp(D,*S.left(S.ps.T),352)); m2=S.gg_maps()[1]; g3=S.gam3()
GV=np.zeros((11,11,11,11,32,32)); g4=gm.asym(4)
for t,A in g4.items():
    for q_ in itertools.permutations(range(4)): GV[tuple(t[i] for i in q_)]=round(np.linalg.det(np.eye(4)[list(q_)]))*A
GV=cln(GV); j,a_,b_,c_,X,Y=np.nonzero(GV); vg=GV[j,a_,b_,c_,X,Y]; del GV
# Gamma with upper labels a,b,c contracted with lower G_abc: raise labels of asym matrices
r=np.array([x for x,_ in RA]); w=np.array([y_ for _,y_ in RA]); m4=((r[a_]*11+r[b_])*11+r[c_],j*1024+X*32+Y,vg*w[a_]*w[b_]*w[c_])
e_=np.arange(11)[:,None]; ab,bb,X2,Y2=np.nonzero(G2u); m6=((((e_*11+ab)*11+bb)).ravel(),(e_*1024+X2*32+Y2).ravel(),np.tile(G2u[ab,bb,X2,Y2],11))
def ti(g): return lin((-1/72,mp(g,*m4,11*1024)),(6/72,mp(g,*m6,11*1024)))
t=ti(S.g); td=ti(S.Dg); Gs=mp(S.g,*g3,1024); te=prod(t,eta_,tr_('bxy,y->bx'),N); ge=prod(Gs,eta_,tr_('xy,y->x'),N)
H_=prod(mp(S.H,*S.hg(),11*1024),eta_,tr_('bxy,y->bx'),N); P=[H_,prod(td,eta_,tr_('bxy,y->bx'),N),prod(Gs,te,tr_('xy,by->bx'),N),prod(t,ge,tr_('bxy,y->bx'),N)]; P=[tr1(mp(z,*S.left(S.ps.T),352)) for z in P]
print('pslash dpsi_i transverse',deg(l))
for sg in itertools.product((1,-1),repeat=2): print('   minus rule, sign of H term %d, sign of Ddot t term %d:'%sg,deg(lin((1,l),(.5*sg[0],P[0]),(-sg[1],P[1]),(1/24,P[2]),(1/72,P[3]))))
