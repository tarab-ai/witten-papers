# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""FLOATING choice (N is free): on 5.5 <= t <= 6 the frame N goes over into the gauge of the outer end,  N - s(t)(F_al kap^al + F_t tau), truncated at |k| <= 40.
Before that the numerical frame is replaced (same cut-off) by the least-squares cubic in t of each Fourier coefficient: the last elements are short and amplify noise in t.
Z at the nodes: the blend of outer_nodes.py with its outer part (2/sqrt3) W^T (Sig + gam m^2) W recomputed in the new frame.
Writes the last six elements (66..71 -> 0..5) as mid_final2.npz and nodes_40_mid_final2.pkl."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import outer_cert as oc
from outer_cert import *
import pickle
def gauge(X,t,D):
    o=model(X,t,D); e=o['eps']; lam=LAMR[0]; (n,n1,n2),(p,p1,p2)=oc.jets(X); N=o['N']; v=lambda q:q.v[:,:,0]; Jm=v(cross(n)@const(X,Ver)); chi,Jc=v(o['chi']),v(o['Jc']); mu=lambda a,b:np.einsum('ikxy,kjxy->ijxy',a,b); Tr=lambda a:np.swapaxes(a,0,1)
    n,n1,n2,p,p1,p2,N=[v(q) for q in (n,n1,n2,p,p1,p2,N)]; H=np.einsum('ij,jkxy->ikxy',Hor,N); tau=mu(Tr(n),N); Xt=H-n*tau; Jp=mu(Jm,p); cJ=np.zeros_like(Xt)
    for i,j,k,g in PHN: cJ[k]-=g*Xt[i]*Jp[j]
    Ft=n+lam*e*p; F1,F2=n1+e*p1,n2+e*p2; m2=mu(Tr(n1),n1); G=m2+e*e*mu(Tr(chi),chi); kap=[(mu(Tr(T),N)-.5*lam*e*e*mu(Tr(c),cJ)-mu(Tr(T),Ft)*tau)/G for T,c in ((n1+e*chi,chi),(n2+e*Jc,Jc))]
    return N,F1*kap[0]+F2*kap[1]+Ft*tau,kap,tau
omodel=lambda X,t,D:model(X,t,D)
if __name__=='__main__':
    KN=40; Mat.strict=False; D=load('mid_final.npz'); X=Ctx(64,0); m0=int(np.ceil(1.1548*KN)); cut=slice(X.M-m0,X.M+m0+1); k0=66; i0=3*k0; Zn=pickle.load(open(SCR+'nodes_40_mid_final.pkl','rb')); out=[]
    q=(D.N.shape[-1]-1)//2; ts=D.T[i0:]; V=np.vander((ts-5.75)*4,4); old=D.N[i0:].copy(); fit=np.tensordot(V@np.linalg.pinv(V),old,1); print('fit in t: largest change of N (l1 norm per node)',' '.join('%.1e'%x for x in abs(old-fit).sum((-1,-2)).max((1,2))))
    smo=lambda u:0. if u<=1e-9 else (1. if u>=1-1e-9 else u**3*(10-15*u+6*u*u)); f3=2/np.sqrt(3); zz={c:dict(Z=[],Zs=[]) for c in (1,-1)}; mz=(Zn['g'].shape[-1]-1)//2; ct=slice(X.M-mz,X.M+mz+1); kz=X.N<=40*40; hm=lambda a:(a+np.conj(a[...,::-1,::-1]))/2
    def Zout(o,gam): Za=np.array([(m.c[:,:,0]-np.swapaxes(m.c[:,:,0],0,1))/2 for m in o['S']])*f3; Zs=(o['Y'].c[:,:,0]+gam*o['mWW'].c[:,:,0])*f3; Zs=(Zs+np.swapaxes(Zs,0,1))/2; return hm(Za*kz)[...,ct,ct],hm(Zs*kz)[...,ct,ct]
    for i in range(i0,len(D.T)): s=smo((D.T[i]-5.5)/.5); D.N[i]=old[i-i0]+s*(fit[i-i0]-old[i-i0])
    for i in range(i0,len(D.T)):
        t=D.T[i]; u=(t-5.5)/.5; s=smo(u); N,sh,kap,tau=gauge(X,t,D); c=X.coef(sh)*(X.N<=KN*KN); c=(c+np.conj(c[...,::-1,::-1]))/2
        a=np.zeros((7,4,2*m0+1,2*m0+1),complex); a[...,m0-q:m0+q+1,m0-q:m0+q+1]=D.N[i]; out.append(a-s*c[...,cut,cut])
        keep=D.N; sz=smo((t-4.5)/1.5)
        for lab,nn in (('new',{i:out[-1]}),('old',{i:np.pad(old[i-i0],[(0,0),(0,0),(m0-q,m0-q),(m0-q,m0-q)])})): D.N=nn; o_=omodel(X,t,D); zz_=[Zout(o_,g) for g in (-.15,-1.85)]; (zn:=zz_) if lab=='new' else (zo:=zz_)
        D.N=keep
        for j,c in enumerate((1,-1)): zz[c]['Z'].append(Zn[c]['Z'][i+1]+sz*(zn[j][0]-zo[j][0])); zz[c]['Zs'].append(Zn[c]['Zs'][i+1]+sz*(zn[j][1]-zo[j][1]))
        if i%3==0 or i==len(D.T)-1: print('t %.4f s %.3f  |kap| <= %.3f |tau| <= %.3f  truncated part of the shift %.1e'%(t,s,max(abs(x).max() for x in kap),abs(tau).max(),abs(X.vals(X.coef(sh)*(X.N>KN*KN))).max()),flush=True)
    r=np.load(SCR+'mid_final.npz'); np.savez(SCR+'mid_final2.npz',T=D.T[i0:],ed=D.ed[k0:],xi=D.xi,F=D.F[i0:],N=np.array(out),C=r['C'],KS=D.KS,KN=KN)
    z={'g':np.concatenate([Zn['g'][:1],Zn['g'][i0+1:]])}
    for c in (1,-1): z[c]={a:np.concatenate([b[:1],b[i0+1:]]) for a,b in Zn[c].items()}
    for c in (1,-1):
        for a in ('Z','Zs'): z[c][a]=np.concatenate([Zn[c][a][:1],np.array(zz[c][a])])
        y=z[c]['Z']; z[c]['Z']=(y-np.swapaxes(y,2,3))/2; y=z[c]['Zs']; z[c]['Zs']=(y+np.swapaxes(y,1,2))/2
    pickle.dump(z,open(SCR+'nodes_40_mid_final2.pkl','wb'))
