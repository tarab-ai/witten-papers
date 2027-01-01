# Context (true and complete): pure mathematics and mathematical physics.
# Z(v) term by term against a direct evaluation with dense arrays at low Theta-degree (coefficients of one random superfield assignment).
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from tform import *
m=3; N=8; Ni,c,inf=background(.4,m,11); f=Flow(Ni,c,N=N,k2=-1.,verbose=False); F=Fields(f); S=TF(F); p=np.zeros(11); p[0]=.5;p[1]=.7;p[10]=.9;p[3]=.4; p[2]=(-p[0]**2+p[1]**2+p[3]**2+p[10]**2)**.5; S.setp(p); z=S.Z(S.vel())
print({a:{d:float('%.3e'%mx({d:b})) for d,b in v.items()} for a,v in z.items()})
# replace the superfields by c-numbers: same formulas with constant random fields, dense einsum
rng=np.random.default_rng(2); cst=lambda A:{0:const(A,1)}; gr=rng.normal(size=(11,)*3); gr=sum(round(np.linalg.det(np.eye(3)[list(q)]))*gr.transpose(q) for q in itertools.permutations(range(3))); dg=gr[::-1,::-1,::-1].copy(); H=rng.normal(size=(11,11)); H=H+H.T; ps=rng.normal(size=(11,32)); et=rng.normal(size=32)
S.g,S.Dg,S.H,S.psp=cst(gr),cst(dg),cst(H),cst(ps); z=S.Z({0:const(et,1)}); es=lambda *a: np.einsum(*a,optimize=True); pu=ieta@ps; eb=et@S.Cps; G3u=S._G3u()
GG=es('acd,bef,ce,df->ab',gr,gr,ieta,ieta); D=dict(H=-.5*es('ab,axy,by->x',H,Gu,pu),dG=-.125*es('abc,abxy,cy->x',dg,G2u,pu),G2=.125*es('ab,axy,by->x',GG,Gu,pu),GGg3=-1/16*es('abc,fde,cf,abdxy,ey->x',gr,gr,ieta,G3u,pu),GGg3g2=1/288*es('abc,abcxz,def,dezy,fy->x',gr,G3u,gr,G2u,pu))
for a in D: print('%-7s %.12g  dense %.12g'%(a,z[a][0].val[0,0],eb@D[a]))
