# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""The explicit approximate solution F^ = e^t y (a choice; stored as exact doubles), proof3.md Section 3.
  t <= t0 = -22 : y = cone + e^{t-t0} (y(t0) - cone);   t0 <= t <= TS = 4.5 : on each element a polynomial of degree PT = 12 in t, |k| <= KF = 48;
  t >= TS : y = n + sum_{j>=1} eps^j f_j, f_1 = psi, n, psi, lam the exact functions, f_j (j >= 2) the doubles of series.npz,
  plus q(t) for TS <= t <= TQ = 35/6: piecewise polynomial of degree PT, |q| about 1e-13 (the decaying modes excited by the errors before TS), cut off on the last element.
y is C^1 in t at every joint: value and slope are prescribed there and each polynomial is corrected by the cubic Hermite interpolant of the (tiny) defects.
usage: python final_F.py high_K.npz high_left.npz high_right.npz high_tail.npz ->  fhat.npz    (coefficients c[element, qc for q: c[element, power of u, 7, m, n], u in [-1,1])"""
import sys,os,math; os.environ.setdefault('TRANS','4,4.5'); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from solve_high import *
PT,KF,TS,TQ=12,48,4.5,35/6
def mulp(A,B,cut=99):                                        # product of polynomials in x with array coefficients (lists), op = plain product
    o=[0.]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B): o[i+j]=o[i+j]+a*b
    return o
def addp(*L): n=max(map(len,L)); return [sum(l_[i] for l_ in L if i<len(l_)) for i in range(n)]
def poly_y(ref,G,L,V,Uk,t0,h,m1,fitb,last):
    """y on [t0,t0+h] as a polynomial in x = (t-t0)/h, formed from the coefficients (no fit: the high coefficients carry only their own relative rounding)"""
    D=ref.D; k=min(max(int(np.searchsorted(ref.ed,t0+1e-9))-1,0),len(ref.ed)-2); H=ref.ed[k+1]-ref.ed[k]; u0,hu=(t0-ref.ed[k])/H,h/H; o=[]
    for v,sl in zip(ref.v,ref.s): a,b,c,d=v[k],v[k+1],H*sl[k],H*sl[k+1]; w=[a,c,3*(b-a)-2*c-d,2*(a-b)+c+d]; o.append([sum(w[p_]*(math.comb(p_,j)*u0**(p_-j)*hu**j) for p_ in range(j,4)) for j in range(4)])
    F=[fitb(x,m1) for x in o[0]]; N=[G.val(x) for x in o[1]]; dc=V@Uk; d=[G.val(L.field(x)) for x in dc]; Nd=[0.]*(len(N)+len(d)-1)
    for i,a in enumerate(N):
        for j,b in enumerate(d): Nd[i+j]=Nd[i+j]+np.einsum('ijxy,jxy->ixy',a,b)
    Nd=[G.coef(x) for x in Nd]; f=ref.f; ser=[fitb(sum((EPS*np.exp((LAM-1)*t0))**j*((LAM-1)*j*h)**p_/math.factorial(p_)*f[j] for j in range(len(f))),m1) for p_ in range(13)]
    if t0>=ref.TB-1e-9: R=ser
    elif t0>=ref.TA-1e-9:
        x0,hx=(t0-ref.TA)/(ref.TB-ref.TA),h/(ref.TB-ref.TA); q=[0,0,0,10.,-15.,6.]; c=[sum(q[p_]*math.comb(p_,j)*x0**(p_-j)*hx**j for p_ in range(j,6)) for j in range(6)]; R=addp(F,mulp(c,addp(ser,[-x for x in F])))
    else: R=F
    if last=='q': return Nd
    if last=='q-end': return mulp([1.,0,-3.,2.],[x for x in Nd])                 # cut-off 1 - 3x^2 + 2x^3
    return addp(R,Nd)
def symF(c):
    """projection of coefficients (...,7,n,n) onto the equivariant maps: y(b,-a-b) = cyclic shift of (t1,t2,t3), y(a+2pi/3,b+2pi/3) = (om t, h), y(b,a) = (t2,t1,t3,-h), y(-th) = (conj t,-h)"""
    M=(c.shape[-1]-1)//2; r=np.arange(-M,M+1); m,n=np.meshgrid(r,r,indexing='ij'); sh=c.shape; c=c.reshape((-1,)+sh[-3:]); t=c[:,0:6:2]+1j*c[:,1:6:2]; h=c[:,6].copy(); fl=lambda x:x[...,::-1,::-1]; h=(h+np.conj(fl(h)))/2
    t=t*((m+n-1)%3==0); h=h*((m+n)%3==0); ok=lambda a,b:(abs(a)<=M)&(abs(b)<=M)
    def at(x,a,b): o=ok(a,b); return np.where(o,x[...,np.where(o,a,0)+M,np.where(o,b,0)+M],0)
    # y o p has the coefficient c(k) at p^*k ; P^*(m,n) = (-n,m-n), inverse (n-m,-m)
    big=~(ok(n-m,-m)&ok(-n,m-n)); t=np.where(big,0,t); h=np.where(big,0,h); T,H=t,h; t1,h1=t,h
    for _ in range(2): t1,h1=at(t1,n-m,-m),at(h1,n-m,-m); t1=t1[:,[2,0,1]]; T=T+t1; H=H+h1      # A^{-1}(y o P), A: t -> (t2,t3,t1)
    t,h=T/3,H/3; t=(t+at(t,n,m)[:,[1,0,2]])/2; h=(h-at(h,n,m))/2; t=(t+np.conj(t))/2; h=(h-fl(h))/2                         # y(-th): coefficient of conj t at k is conj of t at -k, so t(-th) = conj t(th) means real coefficients
    o=np.zeros_like(c); q=np.conj(fl(t)); o[:,0:6:2]=(t+q)/2; o[:,1:6:2]=(t-q)/2j; o[:,6]=h; return o.reshape(sh)
if __name__=='__main__':
    q=np.load(SCR+sys.argv[1]); K,p,U,ed=int(q['K']),int(q['p']),q['U'],q['ed']; ref=Ref(); C=ref.D.C; L=Lin.__new__(Lin); L.R=Cls(C,K,1); L.R.K=K; V=np.linalg.inv(np.vander(q['xn'],increasing=True)); 
    if len(sys.argv)>2:                                       # the cone end from high_left.npz (lower K, same degree)
        z=np.load(SCR+sys.argv[2]); a,b=z['ed'],z['U']; j=int(np.argmin(abs(ed-a[-1]))); assert abs(ed[j]-a[-1])<1e-12 and int(z['p'])==p; w=np.zeros((len(b),U.shape[1])); w[:,:b.shape[1]]=b; print('joint of the two solutions at t = %.4f: largest difference of d %.1e'%(a[-1],abs(w[-1]-U[j*p]).max())); U=np.r_[w[:-1],U[j*p:]]; ed=np.r_[a[:-1],ed[j:]]
    z=np.load(SCR+sys.argv[3]); a,b=z['ed'],z['U']; K2=int(z['K']); j=int(np.argmin(abs(ed-a[0]))); assert abs(ed[j]-a[0])<1e-12 and int(z['p'])==p; L2=Cls(C,K2,1); assert abs(L.R.V-L2.V[:len(L.R.k),:,:L.R.dim]).max()<1e-12
    L.R=L2; L.R.K=K2; print('joint with the last part at t = %.4f: largest difference of d %.1e'%(a[0],abs(b[0,:U.shape[1]]-U[j*p]).max())); U=np.r_[np.pad(U[:j*p],((0,0),(0,b.shape[1]-U.shape[1]))),b]; ed=np.r_[ed[:j],a]
    ne=int(np.argmin(abs(ed-TS))); assert abs(ed[ne]-TS)<1e-12; ed=ed[:ne+1].copy(); ed[ne]=TS
    m1=int(np.ceil(1.1548*KF)); r=np.arange(-m1,m1+1); kk=r[:,None]**2-r[:,None]*r[None]+r[None]**2; G=Grid(200,m1); xs=np.cos(np.pi*(np.arange(PT+3)+.5)/(PT+3)); fit=np.linalg.pinv(np.vander(xs,PT+1,increasing=True)); fitb=lambda c,m:(lambda M:c[...,M-m:M+m+1,M-m:M+m+1] if M>=m else np.pad(c,[(0,0)]*(c.ndim-2)+[(m-M,)*2]*2))((c.shape[-1]-1)//2)
    out=np.zeros((ne,PT+1,7,2*m1+1,2*m1+1),complex); herm=lambda a:(a+np.conj(a[...,::-1,::-1]))/2; big=0.
    for k in range(ne):
        h=ed[k+1]-ed[k]; Y=[]
        if ed[k]>=ref.tc-1e-9:
            Y=poly_y(ref,G,L,V,U[k*p:k*p+p+1],ed[k],h,m1,fitb,False); l_1=lambda a:abs(a).sum((-1,-2)).max(); big=max(big,(abs(np.array(Y))*(kk>KF*KF)).sum((0,-1,-2)).max()); tr=sum(l_1(x) for x in Y[PT+1:]); Y=[x*(kk<=KF*KF) for x in Y[:PT+1]]
            for q_ in range(PT+1): out[k][q_]=sum((math.comb(p_,q_)*.5**p_)*Y[p_] for p_ in range(q_,len(Y)))
            out[k]=herm(out[k])
            if k%6==0 or k>ne-5: print('element %d [%.3f,%.3f] dropped degrees > %d: %.1e  l1 of the coefficients of u^8..: %s'%(k,ed[k],ed[k+1],PT,tr,' '.join('%.0e'%l_1(x) for x in out[k][8:])),flush=True)
            continue
        for x in xs:
            u=(x+1)/2; t=ed[k]+h*u; F,_,N,_=ref(t); d=L.field((u**np.arange(p+1)@V)@U[k*p:k*p+p+1]); s=u**3*(10-15*u+6*u*u) if k==ne-1 else 0.
            z=fitb(F,m1)+G.coef(np.einsum('ijxy,jxy->ixy',G.val(N),G.val(d))); Y.append(z if s==0 else (1-s)*z+s*fitb(ref.ser(t)[0],m1))
        Y=np.array(Y); big=max(big,(abs(Y)*(kk>KF*KF)).sum((-1,-2)).max()); Y=Y*(kk<=KF*KF); Y0=Y[(PT+3)//2].copy(); out[k]=np.tensordot(fit,Y-Y0,1); out[k][0]+=Y0; out[k]=herm(out[k]); e=abs(np.tensordot(np.vander(xs,PT+1,increasing=True),out[k],1)-Y).sum((-1,-2)).max()
        if k%6==0 or k>ne-5: print('element %d [%.3f,%.3f] fit in t: l1 error %.1e  highest coefficients %.1e %.1e  |k|>30: %.1e'%(k,ed[k],ed[k+1],e,abs(out[k][-2]).sum((-1,-2)).max(),abs(out[k][-1]).sum((-1,-2)).max(),(abs(out[k])*(kk>900)).sum((-1,-2)).max()),flush=True)
    print('part |k| > %d cut away: %.1e'%(KF,big)); P=np.arange(PT+1); val=lambda k,x:np.tensordot(x**P,out[k],1); dv=lambda k,x:np.tensordot(P*x**np.maximum(P-1,0),out[k],1)*2/(ed[k+1]-ed[k]); cone=fitb(ref.D.Fc[0],m1); S,St=[fitb(z,m1)*(kk<=KF*KF) for z in ref.ser(TS)]
    z=np.load(SCR+sys.argv[4]); eq,Uq=z['ed'],z['U']; nq=len(eq)-1; assert abs(eq[0]-TS)<1e-9 and abs(eq[-1]-TQ)<1e-9 and int(z['p'])==p; eq=eq.copy(); eq[0]=TS; Lq=Lin.__new__(Lin); Lq.R=Cls(C,int(z['K']),1); Lq.R.K=int(z['K']); qc=np.zeros((nq,PT+1)+out.shape[2:],complex)
    for k in range(nq):
        Y=poly_y(ref,G,Lq,V,Uq[k*p:k*p+p+1],eq[k],eq[k+1]-eq[k],m1,fitb,'q-end' if k==nq-1 else 'q'); tr=sum(abs(x).sum((-1,-2)).max() for x in Y[PT+1:]); Y=[x*(kk<=KF*KF) for x in Y[:PT+1]]
        for q_ in range(PT+1): qc[k][q_]=sum((math.comb(p_,q_)*.5**p_)*Y[p_] for p_ in range(q_,len(Y)))
        qc[k]=herm(qc[k]); print('q, element [%.3f,%.3f] l1 %.1e, dropped %.1e'%(eq[k],eq[k+1],abs(qc[k][0]).sum((-1,-2)).max(),tr))
    QV=lambda k,x:np.tensordot(x**P,qc[k],1); QD=lambda k,x:np.tensordot(P*x**np.maximum(P-1,0),qc[k],1)*2/(eq[k+1]-eq[k]); zq=np.zeros_like(S); endq=[(QV(0,-1.),QD(0,-1.))]+[((QV(k,1.)+QV(k+1,-1.))/2,(QD(k,1.)+QD(k+1,-1.))/2) for k in range(nq-1)]+[(zq,zq)]
    ends=[(val(0,-1.),val(0,-1.)-cone)]+[((val(k,1.)+val(k+1,-1.))/2,(dv(k,1.)+dv(k+1,-1.))/2) for k in range(ne-1)]+[(S+QV(0,-1.),St+QD(0,-1.))]; l1=lambda c:abs(c).sum((-1,-2)).max(); dj=[]
    for k in range(ne):                                       # correction a0 + a1 u + a2 u^2 + a3 u^3 with prescribed defects of value (v) and u-slope (s)
        hh=(ed[k+1]-ed[k])/2; vm,vp,sm,sp=ends[k][0]-val(k,-1.),ends[k+1][0]-val(k,1.),(ends[k][1]-dv(k,-1.))*hh,(ends[k+1][1]-dv(k,1.))*hh; dj.append((l1(vm),l1(vp),l1(sm)/hh,l1(sp)/hh)); out[k][:4]+=herm(np.array([(vm+vp)/2+(sm-sp)/4,(vp-vm)*.75-(sm+sp)/4,(sp-sm)/4,(vm-vp)/4+(sm+sp)/4]))
    for k in range(nq):
        hh=(eq[k+1]-eq[k])/2; vm,vp,sm,sp=endq[k][0]-QV(k,-1.),endq[k+1][0]-QV(k,1.),(endq[k][1]-QD(k,-1.))*hh,(endq[k+1][1]-QD(k,1.))*hh; qc[k][:4]+=herm(np.array([(vm+vp)/2+(sm-sp)/4,(vp-vm)*.75-(sm+sp)/4,(sp-sm)/4,(vm-vp)/4+(sm+sp)/4])); print('   q joint defects %.0e %.0e %.0e %.0e'%tuple(l1(x) for x in (vm,vp,sm,sp)),end='')
    qc=symF(qc); dj=np.array(dj); print('\ndefects at the joints: values %.1e slopes %.1e ; at t0: %.1e, at TS: %.1e %.1e'%(dj[:,:2].max(),dj[1:-1,2:].max(),dj[0,2],dj[-1,1],dj[-1,3])); print('|y(t0) - cone| = %.2e'%l1(val(0,-1.)-cone))
    l_=lambda a:abs(a).sum((-1,-2)).max(); S_=[symF(x) for x in (out,cone,ref.f)]; print('change by the exact average over G: %.1e (elements), %.1e (cone), %.1e (series, relative)'%(l_(out-S_[0]),l_(cone-S_[1]),max(l_(a-b)/l_(a) for a,b in zip(ref.f,S_[2])))); out,cone,ref.f=S_
    np.savez(SCR+'fhat.npz',c=out,ed=ed,cone=cone,KF=KF,PT=PT,EPS=EPS,LAM=LAM,f=ref.f,qc=qc,eq=eq)
