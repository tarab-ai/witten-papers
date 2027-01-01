# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# The expansion T(theta) of symbol.py with (i) a compiled kernel, (ii) nilpotent labels: every field is a dict (A,k) -> array[..., basis of degree k],
# A = bit mask of the plane waves it contains; products of overlapping masks vanish; A=0 means "no label".
import numpy as np, sys, os, ctypes, subprocess
HERE=__file__.rsplit('/',1)[0]
sys.path.insert(0,HERE)
from so9 import *; from grass import Gr
LIB=HERE+'/build/libgcon.dylib'
if not os.path.exists(LIB): os.makedirs(HERE+'/build',exist_ok=True); subprocess.run(['/usr/bin/cc','-O3','-march=native','-shared','-o',LIB,HERE+'/gcon.c','-lpthread'],check=True)
L=ctypes.CDLL(LIB); P=ctypes.c_void_p; L.gcon.argtypes=[ctypes.c_long,P,P,P,P]+[ctypes.c_long]*5+[P,P,P,ctypes.c_int]
ein=lambda *a:np.einsum(*a,optimize=True)
gr=Gr(16); n=-1.; kap=1.; NTH=8
_t={}
def tab(p,q):
    if (p,q) not in _t:
        I,J,K,s=gr.tab(p,q); o=np.argsort(K,kind='stable'); _t[p,q]=[np.ascontiguousarray(I[o],np.int32),np.ascontiguousarray(J[o],np.int32),np.ascontiguousarray(K[o],np.int32),np.ascontiguousarray(s[o],np.int8)]
    return _t[p,q]
def kern(p,q,x,y): # x[P,na,nc], y[Q,nc,nb]
    if np.iscomplexobj(x) or np.iscomplexobj(y):
        x=x+0j;y=y+0j; rr=kern(p,q,x.real,y.real);ii=kern(p,q,x.imag,y.imag);s=kern(p,q,x.real+x.imag,y.real+y.imag); return rr-ii+1j*(s-rr-ii)
    x=np.ascontiguousarray(x,float);y=np.ascontiguousarray(y,float); I,J,K,s=tab(p,q); out=np.zeros((len(gr.sub[p+q]),x.shape[1],y.shape[2]))
    L.gcon(len(I),I.ctypes.data,J.ctypes.data,K.ctypes.data,s.ctypes.data,x.shape[1],y.shape[2],x.shape[2],x.shape[0],y.shape[0],x.ctypes.data,y.ctypes.data,out.ctypes.data,NTH); return out
TOP=8; MAXW=99      # MAXW: largest number of plane waves kept in a product
def con(spec,A,B,top=None):
    top=top or TOP
    l,r=spec.split('->');a,b=l.split(','); c=[z for z in a if z in b]; fa=[z for z in a if z not in c]; fb=[z for z in b if z not in c]; assert all(z not in r for z in c)
    o={}
    for (A1,p),x in A.items():
        x1=np.transpose(x,[a.index(z) for z in fa+c]+[len(a)]); sa=x1.shape[:len(fa)]; X=np.moveaxis(x1.reshape(int(np.prod(sa)),-1,x.shape[-1]),2,0)
        for (A2,q),y in B.items():
            if p+q>top or (A1&A2) or bin(A1|A2).count('1')>MAXW: continue
            y1=np.transpose(y,[b.index(z) for z in c+fb]+[len(b)]); sb=y1.shape[len(c):-1]; Y=np.moveaxis(y1.reshape(-1,int(np.prod(sb)),y.shape[-1]),2,0)
            z=np.moveaxis(kern(p,q,X,Y),0,2).reshape(sa+sb+(-1,)); f=fa+fb; z=np.transpose(z,[f.index(w) for w in r]+[len(f)])
            k=(A1|A2,p+q); o[k]=o[k]+z if k in o else z
    return o
def num(spec,C,A):   # C plain array
    l,r=spec.split('->'); c,a=l.split(','); return {k:ein(c+','+a+'Z->'+r+'Z',C,v) for k,v in A.items()}
def add(*F):
    o={}
    for c,f in F:
        for k,v in f.items(): o[k]=o[k]+c*v if k in o else c*v
    return o
def integ(A): return {k:v/k[1] for k,v in A.items() if k[1]>0}
def cyc(A,ax): return {k:v+np.moveaxis(v,(ax,ax+1,ax+2),(ax+1,ax+2,ax))+np.moveaxis(v,(ax,ax+1,ax+2),(ax+2,ax,ax+1)) for k,v in A.items()}
def sc(c,f): return {k:c*v for k,v in f.items()}
def sw(f,a,b): return {k:np.swapaxes(v,a,b) for k,v in f.items()}
TH={(0,1):np.eye(16)}
def symbol(jets,want=None):
    # jets: dict A -> (R,DR,DDR) in light-cone components (index 0 = '+')
    T=slice(1,None); d=next(iter(jets.values()))[0].shape[0]-1; pad=lambda X:np.pad(X,[(0,9-d)]*X.ndim)
    F=lambda f:{(A,0):pad(f(*J))[...,None] for A,J in jets.items()}
    R=F(lambda R,D,E:R[T,T,T,T]);Rp=F(lambda R,D,E:R[0][T,T,T]);Hb=F(lambda R,D,E:R[0,:,0][T,T])
    dR=F(lambda R,D,E:D[T,T,T,T,T]);dRp=F(lambda R,D,E:D[T,0][:,T,T,T]);pR=F(lambda R,D,E:D[0][T,T,T,T]);pRp=F(lambda R,D,E:D[0,0][T,T,T])
    ddR=F(lambda R,D,E:E[T,T,T,T,T,T]);ddRp=F(lambda R,D,E:E[T,T,0][:,:,T,T,T]);pdR=F(lambda R,D,E:E[0,T][:,T,T,T,T])
    plus=any(np.abs(v).max()>0 for f in (Rp,Hb,pR) for v in f.values())
    gg=num('klxy,y->klx',g2,TH); g1=num('kxy,y->kx',g,TH)
    def spin(X,l): return con(l+'kl,klx->'+l+'x',X,gg)
    psi2=sc(.25,spin(R,'ij')); dpsi2=sc(.25,spin(dR,'aij'))
    def Gof(ps,l): return cyc(sc(n,con('ix,'+l+'jkx->'+l+'ijk',g1,ps)),len(l))
    G=integ(Gof(psi2,'')); dG=integ(Gof(dpsi2,'a'))
    GT=sc(1/24,con('xy,y->x',num('ijkxy,ijk->xy',g3,G),TH))
    Rpt=add((1,Rp),(1,integ(add((-kap/2,con('x,klix->ikl',TH,dpsi2)),(kap/2,con('x,lkix->ikl',TH,dpsi2))))))
    def rhs(RR,dGG,l): return add((.25,con(l+'ikl,klx->'+l+'ix',RR,gg)),(1/24,con(l+'ixy,y->'+l+'ix',num('jklxy,'+l+'ijkl->'+l+'ixy',g3,dGG),TH)))
    psi=integ(rhs(Rpt,dG,''))
    Wn=sc(-kap/2,con('x,imx->im',TH,psi2))
    # only <th, D_iD_k psi_lj> and <th, (D_iD_j G)slash th> are needed for H: contract early
    ddpsi2=sc(.25,con('ijabkl,klx->ijabx',ddR,gg)); ddG=integ(cyc(sc(n,con('ix,abjkx->abijk',g1,ddpsi2)),2))
    a=con('x,ikljx->ijkl',TH,ddpsi2)
    dRpt=add((1,dRp),(1,integ(add((-kap/2,a),(kap/2,sw(a,2,3)),(1,con('im,mjkl->ijkl',Wn,R))))))
    dpsi=integ(add((1,rhs(dRpt,ddG,'a')),(1,con('am,mix->aix',Wn,psi2))))
    K=sc(kap/2,con('x,ijx->ij',TH,dpsi)); H=add((1,Hb),(1,integ(add((1,K),(1,sw(K,0,1))))))
    Wr=sc(-kap/2,con('x,jkx->jk',TH,psi2)); Wp=sc(-kap,con('x,mx->m',TH,psi)); WS=num('abxy,ab->xy',g2/4,Wr)
    def rot(f,nv,sp):
        l='ijklpq'[:nv];s='x' if sp else ''; out=[(1,con(l[a]+'m,'+l.replace(l[a],'m')+s+'->'+l+s,Wr,f)) for a in range(nv)]
        if sp: out.append((1,con('xy,'+l+'y->'+l+'x',WS,f)))
        return add(*out)
    pRt=add((1,pR),(1,integ(rot(R,4,False)))); ggT=num('klxy,y->klx',g2,GT); gT=num('ixy,y->ix',g,GT)
    ppsi2=integ(add((1,sc(.25,con('jklm,lmx->jkx',pRt,gg))),(.25,con('jklm,lmx->jkx',R,ggT)),(1,rot(psi2,2,True))))
    gp=lambda ps,l:num('ixy,'+l+'jky->'+l+'ijkx',g,ps)
    def pGof(pps,ps,l): return cyc(add((n,con('ix,'+l+'jkx->'+l+'ijk',g1,pps)),(n,con('x,'+l+'ijkx->'+l+'ijk',GT,gp(ps,l)))),len(l))
    pG=integ(add((1,pGof(ppsi2,psi2,'')),(1,rot(G,3,False))))
    pdRt=add((1,pdR),(1,integ(rot(dR,5,False))))
    pdpsi2=integ(add((.25,con('ajklm,lmx->ajkx',pdRt,gg)),(.25,con('ajklm,lmx->ajkx',dR,ggT)),(1,rot(dpsi2,3,True))))
    pdG=integ(add((1,pGof(pdpsi2,dpsi2,'a')),(1,rot(dG,4,False))))
    a=add((1,con('x,klix->ikl',TH,pdpsi2)),(1,con('x,klix->ikl',GT,dpsi2)))
    pRpt=add((1,pRp),(1,integ(add((-kap/2,a),(kap/2,sw(a,1,2)),(1,rot(Rpt,3,False)),(1,con('m,mikl->ikl',Wp,R))))))
    dGs=num('jklxy,ijkl->ixy',g3,dG); pdGs=num('jklxy,ijkl->ixy',g3,pdG)
    ppsi=integ(add((.25,con('ikl,klx->ix',pRpt,gg)),(.25,con('ikl,klx->ix',Rpt,ggT)),(1/24,con('ixy,y->ix',pdGs,TH)),(1/24,con('ixy,y->ix',dGs,GT)),(1,rot(psi,1,True)),(1,con('m,mix->ix',Wp,psi2))))
    GG=con('ikl,jkl->ij',G,G); X=con('ijk,ilm->jklm',G,G); pz={}
    pz['HH']=con('ij,ij->',H,H);pz['dGdG']=sc(1/12,con('ijk,ijk->',pG,pG));pz['psidpsi']=con('ix,ix->',psi,ppsi);pz['HGG']=sc(-.25,con('ij,ij->',H,GG));pz['GGGG']=sc(1/48,con('jklm,jlkm->',X,X))
    pz['psiGpsi']=add((1/24,con('xy,xy->',num('ijkxy,ijk->xy',g3,G),con('ix,iy->xy',psi,psi))),(-.5,con('ix,ix->',psi,con('ijk,jkx->ix',G,num('jxy,ky->jkx',g,psi)))))
    return add(*[(1,v) for v in pz.values()]),pz,dict(H=H,G=G,psi=psi,pG=pG,ppsi=ppsi,GG=GG)
if __name__=='__main__':
    import time
    from jets import jets; import symbol as S0
    R,DR,DDR,err=jets(5,np.random.default_rng(1),lc=True); symbol({0:(R,DR,DDR)}); t=time.time(); A=symbol({0:(R,DR,DDR)})[0]; t=time.time()-t
    B=S0.symbol(R,DR,DDR)[0]; print('time of fast.symbol %.1f s; difference from symbol.py by degree:'%t,{k:'%.1e'%np.abs(A[0,k]-B[k]).max() for k in B})
