# Context (true and complete): pure mathematics and mathematical physics.
# Checks of tform.py for a null vector p: H symmetric, H.p=0, Einstein equation H_a^a = G_+^2/12, and n psi_+b^(n) = (D_Theta psi)_+b.
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from tform import *
m=int(sys.argv[1]); N=int(sys.argv[2]); t=time.time(); Ni,c,inf=background(.4,m,11); f=Flow(Ni,c,N=N,k2=-1.,verbose=False); F=Fields(f); S=TF(F); print('fields %.0f s'%(time.time()-t))
p=np.zeros(11); p[0]=1.1;p[1]=.7;p[10]=.9; p[2]=(-p[0]**2+p[1]**2+p[10]**2)**.5; t=time.time(); S.setp(p); print('setp %.0f s'%(time.time()-t)); t=time.time(); T=S.T(); print('T %.0f s'%(time.time()-t))
H=S.H; n_=lambda X:{d:float('%.1e'%mx({d:a})) for d,a in X.items()}
print('H        ',n_(H)); print('H-H^T    ',n_(lin((1,H),(-1,reidx(H,SZ,'ab->ba'))))); print('H.p      ',n_(pcon(H,p,11)))
tr=mp(raise_(H,(11,11),1),np.arange(11)*12,np.zeros(11,int),np.ones(11),1); gg=prod(S.g,raise_(raise_(raise_(S.g,(11,)*3,0),(11,)*3,1),(11,)*3,2),tr_('abc,abc->',coef=1/12),N); print('G_+^2/12 ',n_(gg)); print('H_aa-G^2/12',n_(lin((1,tr),(-1,gg))))
D=S.Deps(F.Th); dif={n:lin((n,{n:S.psp[n]} if n in S.psp else {}),(-1,{n:D[n]} if n in D else {})) for n in range(1,N+1,2)}; print('psi_+    ',n_(S.psp)); print('n psi_+ - D_Theta psi_+',{n:float('%.1e'%mx(v)) for n,v in dif.items()})
print('T        ',n_(T)); print({a:n_(v) for a,v in S.pieces.items()})
