# Context (true and complete): mathematics, calibrated geometry (Cayley four-folds in flat eight-space, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""FLOATING POINT tests for proof4.md (version 2), Sections 2.8, 3.5, 5.1.  Lengths in units of a; |v| = e^t at the vacuum; T = max(1,e^t), m = 1+e^{2t}.
 0. exact graph equation:  N1 = 2 v_sbar + 2 wbar_z , N2 = 2 wbar_s - 2 v_zbar  equal combinations of four complex minors (fit on random Cayley planes)
 1. normalisation: |N1|^2/m^2 + |N2|^2/m against 2(1 - Phi/vol) near the vacuum: ratio, all heights
 2. (5.1): sup over ALL jets of nu (largest singular value) and random jets of u of |(N'(u) - N'(u0))nu| / (eta0^2 e(nu) + eta^2|nu|^2)^{1/2};
    'old' = version 1 (eta0 = a^-2 + flat gradient of dev), 'new' = version 2 (th in the place of eta0); the same for the adjoint
 3. defect: |E(Gamma(u))| / ( eta (|g-1|+|g_h|+T|g_z|+|w|+|w_h|) ) for jets with Lam u = 0
 4. th of the explicit tail T_+ + vacuum, times a^2
 5. Lemma 3.5: a * (L^2 norm over the shell R < rho < 2R, t > 0) of the error of gluing with cut-offs in z/rho (explicit parts), and with cut-offs in arg z
    over |z| > del"""
import numpy as np, itertools
rng=np.random.default_rng(11)
def perm(p): return round(np.linalg.det(np.eye(len(p))[list(p)]))
def wedge(*fs):
    k=len(fs); n=len(fs[0]); out=np.zeros((n,)*k,complex)
    for p in itertools.permutations(range(k)):
        t=fs[p[0]]*perm(p)
        for q in p[1:]: t=np.multiply.outer(t,fs[q])
        out+=t
    return out
e=np.eye(8,dtype=complex); dz,dv,dw,ds=[e[2*i]+1j*e[2*i+1] for i in range(4)]; J=[(0,1),(2,3),(4,5),(6,7)]
Phi=sum(wedge(e[a],e[b],e[c],e[d]) for (a,b),(c,d) in itertools.combinations(J,2)).real+wedge(dz,dv,dw,ds).real
det3=lambda A:np.linalg.det(A)
def jets(U):                                      # U[4 dirs x,y,h,sig ; v1,v2,w1,w2] -> complex 4x4: rows z,zbar,s,sbar ; columns v,vbar,w,wbar
    c=np.stack([U[...,0]+1j*U[...,1],U[...,0]-1j*U[...,1],U[...,2]+1j*U[...,3],U[...,2]-1j*U[...,3]],-1)
    return np.stack([(c[...,0,:]-1j*c[...,1,:])/2,(c[...,0,:]+1j*c[...,1,:])/2,(c[...,2,:]-1j*c[...,3,:])/2,(c[...,2,:]+1j*c[...,3,:])/2],-2)
Z,ZB,S,SB=range(4); V,VB,W,WB=range(4)
terms=[((Z,S,SB),(V,VB,WB)),((SB,Z,ZB),(V,W,WB)),((S,Z,ZB),(V,VB,WB)),((ZB,S,SB),(V,W,WB))]
sub=lambda C,t:C[...,t[0],:][...,:,t[1]]
A=[];b=[]
while len(b)<60:
    Q=np.linalg.qr(rng.normal(size=(8,3)))[0].T; P=np.vstack([Q,np.einsum('abcd,a,b,c->d',Phi,*Q)]); G=P[:,[0,1,6,7]]
    if abs(np.linalg.det(G))<.1: continue
    C=jets(np.linalg.solve(G,P)[:,2:6]); A.append([det3(sub(C,t)) for t in terms]); b.append([2*C[SB,V]+2*C[Z,WB],2*C[S,WB]-2*C[ZB,V]])
A,b=np.array(A),np.array(b); K,_,rk,_=np.linalg.lstsq(A,b,rcond=None); print('0. coefficients of the minors (rows) in N1, N2 (columns), residual %.1e, rank %d:'%(abs(A@K-b).max(),rk)); print(np.round(K,6))
K=np.round(K)
# real trilinear tensor: N_e = lin_e - (1/6) T3[e;i,a;j,b;k,c] U U U
idx=lambda i,a:4*i+a
def cubic(U): C=jets(U); m=np.stack([det3(sub(C,t)) for t in terms],-1); r=m@K; return np.concatenate([r.real,r.imag],-1)        # Re N1, Re N2, Im N1, Im N2
def lin(U): C=jets(U); r=np.stack([2*C[...,SB,V]+2*C[...,Z,WB],2*C[...,S,WB]-2*C[...,ZB,V]],-1); return np.concatenate([r.real,r.imag],-1)
E16=np.eye(16).reshape(16,4,4); T3=np.zeros((4,16,16,16))
for i,j,k in itertools.combinations(range(16),3):
    c=cubic(E16[i]+E16[j]+E16[k])                 # alternating trilinear minors: only the mixed term survives (i<j<k distinct rows and columns)
    if abs(c).max()>1e-12:
        for p in itertools.permutations((i,j,k)): T3[(slice(None),)+p]=c
U=rng.normal(size=(5,4,4)); u=U.reshape(5,16); assert abs(np.einsum('eijk,ni,nj,nk->ne',T3,u,u,u)/6-cubic(U)).max()<1e-10
def dcub(U): u=U.reshape(-1,16); return np.einsum('eijk,ni,nj->nek',T3,u,u)/2                                                    # matrix n x 4 x 16 : derivative of the cubic part
def field(p,ph,pz,w,wh,wz):                       # K-invariant v = p e^{i sig}, w e^{-i sig} at sig = 0 ; pz = (p_x,p_y)
    f=lambda c:np.stack([c.real,c.imag],-1); D=lambda x,y,h,s:np.stack([f(x),f(y),f(h),f(s)],-2)
    return np.concatenate([D(pz[0],pz[1],ph,1j*p),D(wz[0],wz[1],wh,-1j*w)],-1)
def basis(t):                                     # jets of nu: columns for g_x,g_y,(p_h-p)/sqrt m T.., p | q_x,q_y,q_h+q , q  in units with e(nu) = |first 6|^2, |nu|^2 = |last 2|^2
    T=max(1,np.exp(t)); m=1+np.exp(2*t); B=[]
    for part,val in [(k,c) for k in range(8) for c in (1,1j)]:
        z=[np.zeros(1,complex) for _ in range(8)]; z[part]=np.array([val],complex); gx,gy,ph,qx,qy,qh,g,q=z
        p=np.sqrt(m)*g; q_=q ; B.append(field(p,p+m*ph,(np.sqrt(m)*gx,np.sqrt(m)*gy),np.conj(q_),np.conj(np.sqrt(m)*qh-q_),(np.conj(qx),np.conj(qy)))[0].reshape(16))
    return np.array(B).T,m                        # dvol = m dx dy dh:  m|g_z|^2 = |p_z|^2 , |p_h-p|^2/m = m|ph|^2 , |q_h+q|^2 = m|qh|^2 , m|q_z|^2
cx=lambda n:(rng.normal(size=n)+1j*rng.normal(size=n))*10**(-3*rng.random(n)*(rng.random(n)<.7))*(rng.random(n)<.75)
def dev(n,t,size,flat):                           # jets of dev with th = size (new) or flat gradient = size (old)
    T=max(1,np.exp(t)); c=[cx(n) for _ in range(8)]; g,gh,gx,gy,w,wh,wx,wy=c
    if flat: p=T*g*T;ph=p+gh*T*T;pz=(T*gx,T*gy);W_=w*T;Wh=-W_+wh*T;wz=(wx,wy)    # only flat first derivatives restricted
    else: p=T*g;ph=p+T*gh;pz=(gx,gy);W_=w/T;Wh=wh/T;wz=(wx/T,wy/T)
    th=(abs(p)+abs(ph-p)+abs(ph))/T+abs(pz[0])+abs(pz[1])+T*(abs(W_)+abs(Wh)+abs(wz[0])+abs(wz[1])); fl=(abs(pz[0])+abs(pz[1]))/T+(abs(p)+abs(ph))/T**2+(abs(W_)+abs(Wh))/T+abs(wz[0])+abs(wz[1]); s=size/((fl if flat else th)+1e-300)
    p,ph,W_,Wh=[s*x for x in (p,ph,W_,Wh)]; pz=[s*x for x in pz]; wz=[s*x for x in wz]; eta=np.sqrt(abs(pz[0])**2+abs(pz[1])**2)/T+np.sqrt(abs(wz[0])**2+abs(wz[1])**2)
    return field(p,ph,pz,W_,Wh,wz),eta,(p,ph,pz,W_,Wh,wz)
o=np.ones(1); vac=lambda t:field(np.exp(t)*o+0j,np.exp(t)*o+0j,(0j*o,0j*o),0j*o,0j*o,(0j*o,0j*o))
def sup51(t,size,flat,adj=False,n=6000,la=8.):
    D,eta,_=dev(n,t,size,flat); B,m=basis(t); M=dcub(vac(t)+D)-dcub(vac(t)); r=np.sqrt(m)
    if not adj: M=M@B; M=M*np.array([1/m,1/r,1/m,1/r])[None,:,None]                       # unit frames of the target, per dvol
    else:                                          # minors are null forms: the adjoint has the same minors with the test field in the place of nu
        Tm=np.einsum('eijk,ni,nj->nek',T3,(vac(t)+D).reshape(-1,16),(vac(t)+D).reshape(-1,16))/2-np.einsum('eijk,ni,nj->nek',T3,vac(t).reshape(-1,16),vac(t).reshape(-1,16))/2   # d/d nu_(k,c) of N_e
        # adjoint: out_c = - sum_e,k  Coef[e;k,c] d_k phi_e ; phi = (phi1 , sqrt m phi2): phi1 ~ q-type, sqrt m phi2 ~ p-type (Section 2.5)
        Tm=Tm.reshape(len(D),4,4,4); C=[]          # n,e,k,c
        for part,val in [(k,c) for k in range(8) for c in (1,1j)]:
            z=[0j]*8; z[part]=val; gx,gy,ph,qx,qy,qh,g,q=z; p=r*g; f2=[r*gx,r*gy,p+m*ph,1j*p]; f1=[qx,qy,r*qh-q,1j*q]
            ph_=np.array([[x.real for x in f1],[x.real for x in f2],[x.imag for x in f1],[x.imag for x in f2]])  # e,k
            C.append(-np.einsum('nekc,ek->nc',Tm,ph_))
        M=np.stack(C,-1)*np.array([r,r,1,1])[None,:,None]/m
    w=np.concatenate([np.repeat(1/size*o,12)[None,:]*np.ones((n,1)),1/np.maximum(eta,1e-300)[:,None]*np.ones((1,4))],1); sel=eta>1e-6*size
    return np.linalg.svd(M[sel]*w[sel][:,None,:],compute_uv=False)[:,0].max()
def ratio1(t,size,n=300):
    D,_,_=dev(n,t,size,False); U=vac(t)+D; m=1+np.exp(2*t); N=lin(U)-cubic(U); nn=(N[:,0]**2+N[:,2]**2)/m**2+(N[:,1]**2+N[:,3]**2)/m; r=[]
    for i in range(n):
        P=np.zeros((4,8)); P[0,0]=P[1,1]=P[2,6]=P[3,7]=1; P[:,2:6]=U[i]; Pn=np.linalg.inv(np.linalg.cholesky(P@P.T))@P; F=Phi
        for x in Pn: F=np.tensordot(x,F,(0,0))
        if nn[i]>1e-3*size**2/m: r.append(2*(1-abs(F.real))/nn[i])
    return min(r),max(r)
def supE(t,size,n=60000):
    et=np.exp(t); m=1+et*et; T=max(1,et); D,eta,(p,ph,pz,w,wh,wz)=dev(n,t,size,False); DQ=np.conj(wz[0]+1j*wz[1]); ph=p-m*DQ; wh=-w+np.conj(pz[0]+1j*pz[1]); U=vac(t)+field(p,ph,pz,w,wh,wz); N=lin(U)-cubic(U)
    E=np.sqrt((N[:,0]**2+N[:,2]**2)/m**2+(N[:,1]**2+N[:,3]**2)/m); z=np.sqrt(abs(pz[0])**2+abs(pz[1])**2); B=(abs(p)+abs(ph-p))/T+z+abs(w)+abs(wh); s=eta>1e-9*size; return (E[s]/(eta*B)[s]).max()
if __name__=='__main__':
    f=lambda L:' '.join('%7.2f'%x for x in L); tt=range(7)
    print('1. 2(1-Phi/vol) / (|N1|^2/m^2+|N2|^2/m), th = 1e-2, t = 0..6: min',f([ratio1(t,1e-2)[0] for t in tt]),' max',f([ratio1(t,1e-2)[1] for t in tt]))
    for la in (4.,8.):
        for nm,size in (('a^-1.9',np.exp(-1.9*la)),('0.05',.05)):
            print('2. log a = %g, size %s, t = 0..6 : old'%(la,nm),f([sup51(t,size,True) for t in tt]),'| new',f([sup51(t,size,False) for t in tt]),'| new, adjoint',f([sup51(t,size,False,True) for t in tt]),flush=True)
    print('2. size 0.05, t = -4..-1        : new',f([sup51(t,.05,False) for t in range(-4,0)]),'| adjoint',f([sup51(t,.05,False,True) for t in range(-4,0)]))
    for size in (1e-3,1e-2): print('3. size %.0e, t = 0..6 : |E|/table'%size,f([supE(t,size) for t in tt]))
    c1=-np.sqrt(3)/2; y=np.r_[0,np.logspace(-4,6,4001)]
    for la in (4.,8.):
        a=np.exp(la); L=[]
        for t in tt:
            T=np.exp(t); s=np.sqrt(y*y+T*T); L.append((a*a*(a**-2*abs(c1)*(1/s+T*T/s**3+T*y/s**3)+T*a**-2/T*(abs(-.5+1j*c1*y/s)+abs(-(-.5+1j*c1*y/s)-1j*c1*y*T*T/s**3)+abs(c1)*T*T/s**3))).max())
        print('4. log a = %g, t = 0..6 : a^2 th of vacuum + T_+'%la,f(L))
    # 5.
    om=np.exp(2j*np.pi/3); step=lambda x:np.where(x<=0,1.,np.where(x>=1,0.,1-np.clip(x,0,1)**3*(10-15*np.clip(x,0,1)+6*np.clip(x,0,1)**2)))
    def pieces(z,t,new):
        T=np.exp(t); r=np.sqrt(1+abs(z)**2+T*T); s1=0;s2=0;th_=0
        for j in range(3):
            zj=z*om**(-j); S_=np.sqrt(zj.imag**2+T*T); th=step((abs(z/r-om**j)-.3)/.3) if new else step((abs(np.angle(zj))-.17)/.35); s1=s1+th/S_; s2=s2+th*om**j*(-.5+1j*c1*zj.imag/S_); th_=th_+th
        ang=np.angle(z)%(2*np.pi); k=np.floor(ang/(2*np.pi/3)); x=ang-(2*np.pi/3)*np.round(ang/(2*np.pi/3)); near=np.round(ang/(2*np.pi/3)); u=np.clip((x+.1)/.2,0,1); u=u**3*(10-15*u+6*u*u); Bz=om**near*(om*(1-u)+om**2*u); chi=1-step((abs(z)/r-.3)/.45)
        return s1,s2+(1-th_)*(chi*Bz if new else np.array([om**2,1,om])[k.astype(int)%3])
    def ff(z,t,new,h=1e-4):
        d=lambda i:[(p1-p0)/(2*h) for p1,p0 in zip(pieces(z+(h if i==0 else 1j*h if i==1 else 0),t+(h if i==2 else 0),new),pieces(z-(h if i==0 else 1j*h if i==1 else 0),t-(h if i==2 else 0),new))]
        (sx,kx),(sy,ky),(st,kt)=d(0),d(1),d(2); return abs(c1*st+kx-1j*ky)**2+abs(np.exp(-t)*kt-np.exp(t)*c1*(sx+1j*sy))**2
    def shell(R,new,dl=1e-3,n=(160,240,60)):
        lr=np.linspace(np.log(dl),np.log(2*R),n[0]*2); ph=(np.arange(n[1])+.5)*2*np.pi/n[1]; t=np.linspace(0,np.log(2*R),n[2]); LR,PH,TT=np.meshgrid(lr,ph,t,indexing='ij'); z=np.exp(LR+1j*PH); rho=np.sqrt(1+abs(z)**2+np.exp(2*TT))
        F=ff(z,TT,new,)*np.exp(2*LR)*((rho>R)&(rho<2*R)); F=np.where(abs(z)<3e-3,0,F) if dl<3e-3 else F; return np.sqrt(F.sum()*(lr[1]-lr[0])*(2*np.pi/n[1])*(t[1]-t[0]))
    print('5. a |f|_{L^2(shell R), t>0}, R = 2,4,..,64 : cut-offs in z/rho',f([shell(2.**k,True,.01) for k in range(1,7)]))
    print('   cut-offs in arg z, R = 8, |z| > del = 1, 1e-1, 1e-2 : square of the norm',f([shell(8.,False,d)**2 for d in (1.,.1,.01)]),' (grows by a constant per factor 10: logarithmic divergence)')
