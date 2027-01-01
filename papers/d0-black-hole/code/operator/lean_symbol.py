# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Same expansion T(theta) as fast.py with less memory: closed form of H_ij, no stored second derivatives of G. Transverse indices run over 1..D,
# except for G_ijk, where they run over 1..9. Result only for theta-degrees in `want`.
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
import fast as F
from fast import *
pc=lambda A:bin(A).count('1')
def symbol2(jets,want=(0,2,4,6,8),maxw=99,gam=None):
    # gam: list of N matrices, the first D belong to the curved directions (a zero matrix = direction not allowed in spin indices), the others to flat ones
    if gam is None: G1,G2,G3=g,g2,g3
    else:
        G1=gam; N_=len(gam); G2=ein('aij,bjk->abik',gam,gam); G3=ein('abij,cjk->abcik',G2,gam)
        G2=(G2-G2.swapaxes(0,1))/2; G3=asym3(G3)
    NG=len(G1)
    T=slice(1,None); D=next(iter(jets.values()))[0].shape[0]-1
    Fi=lambda f:{(A,0):z[...,None] for A,j in jets.items() for z in [f(*j)] if np.abs(z).max()>0}
    def pad(f,ax): return {k:np.pad(v,[(0,NG-D) if i in ax else (0,0) for i in range(v.ndim)]) for k,v in f.items()}
    R=Fi(lambda R,d,E:R[T,T,T,T]);Rp=Fi(lambda R,d,E:R[0][T,T,T]);Hb=Fi(lambda R,d,E:R[0,:,0][T,T])
    dR=Fi(lambda R,d,E:d[T,T,T,T,T]);dRp=Fi(lambda R,d,E:d[T,0][:,T,T,T]);pR=Fi(lambda R,d,E:d[0][T,T,T,T]);pRp=Fi(lambda R,d,E:d[0,0][T,T,T])
    ddR=Fi(lambda R,d,E:E[T,T,T,T,T,T]);pdR=Fi(lambda R,d,E:E[0,T][:,T,T,T,T])
    g2_=G2[:D,:D]; JJ={(0,2):gr.two(g2_)}
    gg=num('klxy,y->klx',g2_,TH); g1=num('kxy,y->kx',G1,TH); g3T=num('ijkxy,y->ijkx',G3,TH)
    old=F.MAXW; F.MAXW=maxw; W1=maxw-1
    # H_ij
    rho=con('ijkl,kl->ij',R,JJ); a=sc(1/8,con('ijkl,kl->ij',dRp,JJ)); b=sc(1/128,con('ijab,ab->ij',con('ijabkl,kl->ijab',ddR,JJ),JJ))
    H=add((1,Hb),(.5,a),(.5,sw(a,0,1)),(.5,b),(.5,sw(b,0,1)),(1/256,con('ik,jk->ij',rho,rho)))
    F.MAXW=W1
    psi2=sc(.25,con('ijkl,klx->ijx',R,gg)); dpsi2=sc(.25,con('aijkl,klx->aijx',dR,gg))
    G=integ(cyc(pad(sc(n,con('ix,jkx->ijk',g1,psi2)),(1,2)),0))
    dG=integ(cyc(pad(sc(n,con('ix,ajkx->aijk',g1,dpsi2)),(2,3)),1))
    GT=sc(1/24,con('xy,y->x',num('ijkxy,ijk->xy',G3,G),TH))
    Rpt=add((1,Rp),(kap/16,con('iklab,ab->ikl',dR,JJ)))
    dGT=con('ijkx,aijk->ax',g3T,dG)                                     # (D_a G)slash theta
    psi=integ(add((.25,con('ikl,klx->ix',Rpt,gg)),(1/24,dGT)))
    Wr=sc(-kap/2,con('x,jkx->jk',TH,psi2)); Wp=sc(-kap,con('x,mx->m',TH,psi)); WS=num('abxy,ab->xy',g2_/4,Wr)
    def rot(f,nv,sp,cut=()):
        l='ijklpq'[:nv];s='x' if sp else ''; out=[]
        for a in range(nv):
            f1={k:np.take(v,range(D),axis=a) for k,v in f.items()}
            z=con(l[a]+'m,'+l.replace(l[a],'m')+s+'->'+l+s,Wr,f1); out.append((1,pad(z,(a,)) if a in cut else z))
        if sp: out.append((1,con('xy,'+l+'y->'+l+'x',WS,f)))
        return add(*out)
    ggT=num('klxy,y->klx',g2_,GT); gT=num('ixy,y->ix',G1,GT)
    pRt=add((1,pR),(1,integ(rot(R,4,False))))
    ppsi2=integ(add((.25,con('jklm,lmx->jkx',pRt,gg)),(.25,con('jklm,lmx->jkx',R,ggT)),(1,rot(psi2,2,True))))
    # <GT,g_i psi> = (g_i GT)_z psi_z
    pG=integ(add((1,cyc(pad(sc(n,add((1,con('ix,jkx->ijk',g1,ppsi2)),(1,con('ix,jkx->ijk',gT,psi2)))),(1,2)),0)),(1,rot(G,3,False,(0,1,2)))))
    if True:
        pdRt=add((1,pdR),(1,integ(rot(dR,5,False))))
        pdpsi2=integ(add((.25,con('ajklm,lmx->ajkx',pdRt,gg)),(.25,con('ajklm,lmx->ajkx',dR,ggT)),(1,rot(dpsi2,3,True))))
        # (D_+D_a G)slash theta, integrated: degree m of D_+D_aG carries 1/m, i.e. degree m+1 of the product carries 1/m
        g3D=G3[:,:D,:D]; 
        C1=sc(3*n,con('ijkx,iz->jkxz',num('ijkxy,y->ijkx',g3D,TH),g1))
        s1=con('jkxz,ajkz->ax',C1,pdpsi2)
        C2=sc(3*n,con('ijkx,iz->jkxz',num('ijkxy,y->ijkx',g3D,TH),gT)); s2=con('jkxz,ajkz->ax',C2,dpsi2)
        dGc={k:v[:,:D] for k,v in dG.items()}; M=con('ijkx,amjk->amix',{k:v[:D] for k,v in g3T.items()},dGc)
        s3=add((1,con('am,mx->ax',Wr,dGT)),(3,con('im,amix->ax',Wr,M)))
        # sign: moving the even W through the spinor is free
        pdGT={(A,k):v/(k-1) for (A,k),v in add((1,s1),(1,s2),(1,s3)).items()}
        a=add((1,con('x,klix->ikl',TH,pdpsi2)),(1,con('x,klix->ikl',GT,dpsi2)))
        pRpt=add((1,pRp),(1,integ(add((-kap/2,a),(kap/2,sw(a,1,2)),(1,rot(Rpt,3,False)),(1,con('m,mikl->ikl',Wp,R))))))
        # (D_a G)slash GT
        dGG=con('axy,y->ax',num('ijkxy,aijk->axy',G3,dG),GT)
        ppsi=integ(add((.25,con('ikl,klx->ix',pRpt,gg)),(.25,con('ikl,klx->ix',Rpt,ggT)),(1/24,pdGT),(1/24,dGG),(1,rot(psi,1,True)),(1,con('m,mix->ix',Wp,psi2))))
    F.MAXW=maxw; pz={}; pz['HH']=con('ij,ij->',H,H); pz['dGdG']=sc(1/12,con('ijk,ijk->',pG,pG)); pz['psidpsi']=con('ix,ix->',psi,ppsi)
    GG=con('ikl,jkl->ij',{k:v[:D] for k,v in G.items()},{k:v[:D] for k,v in G.items()}); pz['HGG']=sc(-.25,con('ij,ij->',H,GG))
    pz['psiGpsi']=add((1/24,con('xy,xy->',num('ijkxy,ijk->xy',G3,G),con('ix,iy->xy',psi,psi))),(-.5,con('ix,ix->',psi,con('ijk,jkx->ix',{k:v[:D,:,:D] for k,v in G.items()},num('jxy,ky->jkx',G1,psi)))))
    # G^4: only pairs of pairs, built on the fly
    def X(A1):
        if A1==0: a=b=G; return con('ijk,ilm->jklm',{k:v for k,v in G.items() if k[0]==0},{k:v for k,v in G.items() if k[0]==0})
        o={}
        for (a,p),x in G.items():
            if a and a&~A1==0 and a!=A1 and (A1^a,2) in G: o=add((1,o),(1,con('ijk,ilm->jklm',{(a,2):x},{(A1^a,2):G[A1^a,2]})))
        return o
    if 8 in want and maxw>=4:
        ms=sorted({k[0] for k in G}); res={}
        if ms==[0]:       # sum over the index j one value at a time: X_{jklm} X_{jlkm}
            G0={k:v for k,v in G.items()}
            for j in range(NG):
                x=con('ik,ilm->klm',{k:v[:,j] for k,v in G0.items()},G0); res=add((1,res),(1/48,con('klm,lkm->',x,x)))
        else:
            U=0
            for m in ms: U|=m
            four=[A for A in range(1,U+1) if A&~U==0 and 4<=pc(A)<=maxw]
            for A in four:
                low=A&-A; B=(A-1)&A; 
                while B:
                    if B&low and pc(B)>=2 and pc(A^B)>=2:
                        z=con('jklm,jlkm->',X(B),X(A^B)); res=add((1,res),(2/48,z))
                    B=(B-1)&A
        pz['GGGG']=res
    F.MAXW=old
    tot=add(*[(1,v) for v in pz.values()]); return tot,pz,dict(H=H,G=G,psi=psi,pG=pG,ppsi=ppsi,GG=GG)
if __name__=='__main__':
    import time; from jets import jets
    for d,seed in ((4,1),(5,2)):
        R,DR,DDR,err=jets(d+1,np.random.default_rng(seed),lc=True); A=symbol({0:(R,DR,DDR)})[1]; t=time.time(); B=symbol2({0:(R,DR,DDR)})[1]; t=time.time()-t
        for nm in A: print('d=%d %-8s difference from fast.py:'%(d,nm),{k[1]:'%.1e (%.1e)'%(np.abs(A[nm][k]-B[nm][k]).max(),np.abs(A[nm][k]).max()) for k in sorted(A[nm])},end='\n')
        print('  time %.1f s'%t)
