# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# T(theta) on a Ricci-flat background with zero flux, from the 2-jet of the curvature, to all orders in theta (degree <= 8).
# Input: light-cone jets (index 0 = '+', 1..d transverse) R, DR, DDR of jets.py. Every field is a dict degree -> array[..., basis].
import numpy as np, sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
from so9 import *; from grass import Gr
ein=lambda *a:np.einsum(*a,optimize=True)
gr=Gr(16); n=-1.; kap=1.
TH={1:np.eye(16)}                                        # theta^x, array [x, basis]
def add(*F):
    o={}
    for c,f in F:
        for k,v in f.items(): o[k]=o[k]+c*v if k in o else c*v
    return o
def con(spec,A,B,top=8):  # einsum on leading indices with the exterior product on the last one: 'ij,jk->ik'
    l,r=spec.split('->'); a,b=l.split(','); out={}
    for p,x in A.items():
        for q,y in B.items():
            if p+q>top: continue
            I,J,K,sg=gr.tab(p,q); N=len(gr.sub[p+q])
            # contract via dense intermediate in blocks to keep memory small
            v=None; step=max(1,int(4e6//max(1,np.prod([dict(zip(a+b,x.shape[:-1]+y.shape[:-1]))[c] for c in set(a+b)]))))
            shp=tuple(dict(zip(a+b,x.shape[:-1]+y.shape[:-1]))[c] for c in r); res=np.zeros((int(np.prod(shp)) if shp else 1,N),dtype=np.result_type(x,y))
            for s in range(0,len(K),step):
                z=np.einsum(a+'Z,'+b+'Z,Z->'+r+'Z',x[...,I[s:s+step]],y[...,J[s:s+step]],sg[s:s+step],optimize=['einsum_path',(0,1,2)]).reshape(res.shape[0],-1); k=K[s:s+step]
                order=np.argsort(k,kind='stable'); ks=k[order]; st=np.r_[0,np.nonzero(np.diff(ks))[0]+1]
                res[:,ks[st]]+=np.add.reduceat(z[:,order],st,axis=1)
            out[p+q]=out.get(p+q,0)+res.reshape(shp+(N,))
    return out
def num(spec,C,A):        # numeric tensor times field; field index string without basis
    l,r=spec.split('->'); c,a=l.split(','); return {k:ein(c+','+a+'Z->'+r+'Z',C,v) for k,v in A.items()}
def integ(A): return {k:v/k for k,v in A.items() if k>0}
def cyc(A,ax): # A[...i,j,k,K] + cyclic on the three axes starting at ax
    return {k:v+np.moveaxis(v,(ax,ax+1,ax+2),(ax+1,ax+2,ax))+np.moveaxis(v,(ax,ax+1,ax+2),(ax+2,ax,ax+1)) for k,v in A.items()}
def const(X): return {0:X[...,None]}
def symbol(R0,DR0,DDR0,parts=False):
    d=R0.shape[0]-1; pad=lambda X:np.pad(X,[(0,9-d)]*X.ndim)
    T=slice(1,None)
    R=pad(R0[T,T,T,T]); Rp=pad(R0[0][T,T,T]); Hb=pad(R0[0,:,0,:][T,T])             # R_ijkl, R_{+ikl}, R_{+i+j}
    dR=pad(DR0[T,T,T,T,T]); dRp=pad(DR0[T,0][:,T,T,T]); pR=pad(DR0[0][T,T,T,T]); pRp=pad(DR0[0,0][T,T,T])
    ddR=pad(DDR0[T,T,T,T,T,T]); ddRp=pad(DDR0[T,T,0][:,:,T,T,T]); pdR=pad(DDR0[0,T][:,T,T,T,T]); 
    J=con('x,x->',TH,TH)                                                           # dummy to warm up
    gg=num('klxy,y->klx',g2,TH); g1=num('kxy,y->kx',g,TH)
    spin=lambda X:num(X.ndim and 'abklm,klmx->abx'.replace('abklm',''.join('abcdef'[:X.ndim-2])+'kl').replace('klmx','klx').replace('->abx','->'+'abcdef'[:X.ndim-2]+'x'),X,gg)   # X_..kl g_kl theta
    sc=lambda c,f:{k:c*v for k,v in f.items()}
    psi2=sc(.25,spin(R)); dpsi2=sc(.25,spin(dR))                                    # psi_ij, D_k psi_ij
    def Gof(ps):   # n <th,g_i psi_jk>+cyc, ps[...,j,k,x]
        m=next(iter(ps.values())).ndim-4; L='abc'[:m]; return cyc(sc(n,con('ix,'+L+'jkx->'+L+'ijk',g1,ps)),m)
    G=integ(Gof(psi2)); dG=integ(Gof(dpsi2))
    Gs=lambda F,S,L='':con(L+'xy,y->'+L+'x',num('ijkxy,'+L+'ijk->'+L+'xy',g3,F),S)    # Fslash S
    GT=sc(1/24,Gs(G,TH))                                                            # D_+ theta
    Rpt=add((1,const(Rp)),(1,integ(add((-kap/2,con('x,klix->ikl',TH,dpsi2)),(kap/2,con('x,lkix->ikl',TH,dpsi2))))))  # R_{+ikl}(theta)
    dpsi_rhs=lambda RR,dGG,L:add((.25,con(L+'ikl,klx->'+L+'ix',RR,gg)),(1/24,con(L+'ixy,y->'+L+'ix',num('jklxy,'+L+'ijkl->'+L+'ixy',g3,dGG),TH)))
    psi=integ(dpsi_rhs(Rpt,dG,''))                                                  # psi_{+i}
    # null rotation W_{i,+m}=-(k/2)<th,psi_im>
    Wn=sc(-kap/2,con('x,imx->im',TH,psi2))
    ddpsi2=sc(.25,spin(ddR)); ddG=integ(Gof(ddpsi2))                                # D_iD_k psi_lm, D_iD_j G
    # D_i R_{+jkl}: D_i of (-k/2)(<th,D_k psi_lj>-<th,D_l psi_kj>) + W_{i,+m}R_mjkl
    dRpt=add((1,const(dRp)),(1,integ(add((-kap/2,con('x,ikljx->ijkl',TH,ddpsi2)),(kap/2,con('x,ilkjx->ijkl',TH,ddpsi2)),(1,num('mjkl,im->ijkl',R,Wn))))))
    dpsi=integ(add((1,dpsi_rhs(dRpt,ddG,'i'.replace('i','a'))) ,(1,con('am,mix->aix',Wn,psi2))))   # D_a psi_{+i}
    K=sc(kap/2,con('x,ijx->ij',TH,dpsi)); H=add((1,const(Hb)),(1,integ(add((1,K),(1,{k:np.swapaxes(v,0,1) for k,v in K.items()})))))
    # derivatives along p
    Wr=sc(-kap/2,con('x,jkx->jk',TH,psi2)); Wp=sc(-kap,con('x,mx->m',TH,psi))         # W_{+,jk}, W_{+,+m}
    WS=num('abxy,ab->xy',g2/4,Wr)
    def rot(F,nv,sp):   # rotate nv vector indices (and the spinor index)
        L='ijklpq'[:nv]; s='x' if sp else ''; out=[]
        for a in range(nv):
            M=L.replace(L[a],'m'); out.append((1,con(L[a]+'m,'+M+s+'->'+L+s,Wr,F)))
        if sp: out.append((1,con('xy,'+L+'y->'+L+'x',WS,F)))
        return add(*out)
    def rhsolve(src,nv,sp=False): return src
    pRt=add((1,const(pR))); 
    def rotnum(X,nv): return rot(const(X),nv,False)
    pRt=add((1,const(pR)),(1,integ(rotnum(R,4))))                                   # D_+R_jklm
    ggT=num('klxy,y->klx',g2,GT)
    ppsi2=integ(add((.25,con('jklm,lmx->jkx',pRt,gg)),(.25,num('jklm,lmx->jkx',R,ggT)),(1,rot(psi2,2,True))))
    gT=num('ixy,y->ix',g,GT)
    def pGof(pps,ps,L): return cyc(add((n,con('ix,'+L+'jkx->'+L+'ijk',g1,pps)),(n,con('x,'+L+'ijkx->'+L+'ijk',GT,num('ixy,'+L+'jky->'+L+'ijkx',g,ps)))),len(L))
    pG=integ(add((1,pGof(ppsi2,psi2,'')),(1,rot(G,3,False))))                        # D_+ G
    pdRt=add((1,const(pdR)),(1,integ(rotnum(dR,5))))
    pdpsi2=integ(add((.25,con('ajklm,lmx->ajkx',pdRt,gg)),(.25,num('ajklm,lmx->ajkx',dR,ggT)),(1,rot(dpsi2,3,True))))  # D_+D_a psi_jk
    pdG=integ(add((1,pGof(pdpsi2,dpsi2,'a')),(1,rot(dG,4,False))))
    a=add((1,con('x,klix->ikl',TH,pdpsi2)),(1,con('x,klix->ikl',GT,dpsi2)))
    pRpt=add((1,const(pRp)),(1,integ(add((-kap/2,a),(kap/2,{k:np.swapaxes(v,1,2) for k,v in a.items()}),(1,rot(Rpt,3,False)),(1,num('mikl,m->ikl',R,Wp))))))
    dGs=num('jklxy,ijkl->ixy',g3,dG); pdGs=num('jklxy,ijkl->ixy',g3,pdG)
    ppsi=integ(add((.25,con('ikl,klx->ix',pRpt,gg)),(.25,con('ikl,klx->ix',Rpt,ggT)),(1/24,con('ixy,y->ix',pdGs,TH)),(1/24,con('ixy,y->ix',dGs,GT)),(1,rot(psi,1,True)),(1,con('m,mix->ix',Wp,psi2))))
    GG=con('ikl,jkl->ij',G,G)
    P={}
    P['HH']=con('ij,ij->',H,H); P['dGdG']=sc(1/12,con('ijk,ijk->',pG,pG)); P['psidpsi']=con('ix,ix->',psi,ppsi)
    P['HGG']=sc(-.25,con('ij,ij->',H,GG))
    X=con('ijk,ilm->jklm',G,G); P['GGGG']=sc(1/48,con('jklm,jlkm->',X,X))           # G_ijk G_ilm G_njl G_nkm
    P['psiGpsi']=add((1/24,con('xy,xy->',num('ijkxy,ijk->xy',g3,G),con('ix,iy->xy',psi,psi))),(-.5,con('ix,ix->',psi,con('ijk,jkx->ix',G,num('jxy,ky->jkx',g,psi)))))
    tot=add(*[(1,v) for v in P.values()])
    fields=dict(H=H,G=G,psi=psi,pG=pG,ppsi=ppsi,GG=GG,psi2=psi2,Rp=Rpt)
    return (tot,P,fields)
