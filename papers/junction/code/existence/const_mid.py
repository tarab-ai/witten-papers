# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS upper bounds of the pointwise constants of the Newton-Kantorovich argument for t <= 6 (proof3.md, Section 5).
Every function f(t,x) used is a trigonometric polynomial in x with coefficients polynomial in t.  On a cell (|t-tc| <= ht, x in a disc of radius h around a grid
point x_i, h = covering radius of the grid) f = sum_j A_j(x) s^j, |s| <= 1, and
    |f - A_0(x_i)| <= |A_1(x_i)| + h |grad A_0(x_i)| + h l1(|k| A_1) + (h^2/2) l1(|k|^2 A_0) + sum_{j>=2} l1(A_j) .
All constants are increasing functions of the norms, so they are evaluated with |value| + radius (denominators with |value| - radius).
The stored polynomials differ from y^ by the corrections of joints.py (C^1 at the joints), the average over G, the radii of n, psi, lam and (4.5 <= t <= 35/6) by q:
the l^1 norms of all derivatives used of these differences are added to every radius of a field formed from y^ ('err', from joints.npz).
Only one grid point of each orbit of G is used (all constants are G-invariant).   usage: python const_mid.py first last [sub]   (cells of the list below) -> const_mid_*.npz"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from solve_high import *
import pickle
UPR=1+1e-9; s3=np.sqrt(3); KAPL,CDL,CGL=.05,.058,.078          # constants of the layer 5.8333 <= t <= 6 (proof3.md, Section 3)
def reps(L):
    """one point of every orbit of the grid under G: P (a,b)->(b,-a-b), T swap, R -, translation by (2pi/3)(1,1)... checked by the invariance of the data"""
    a,b=np.meshgrid(np.arange(L),np.arange(L),indexing='ij'); a,b=a.ravel(),b.ravel(); best=a*L+b; q=L//3
    for sh in range(3):
        for rf in (1,-1):
            for sw in (0,1):
                x,y=(b,a) if sw else (a,b); x,y=(rf*x+sh*q)%L,(rf*y+sh*q)%L
                for r in range(3): x,y=y,(-x-y)%L; best=np.minimum(best,x*L+y)
    i=np.unique(best); return i//L,i%L
def points(levels):
    """union of the grids L_i on the zones r_{i+1} <= r <= r_i around the three cores (2pi/3)(j,j) (r = conformal distance), each point with its covering radius:
    levels = [(L, r_out)], first r_out = infinity; the zones overlap by the covering radii, so the discs cover T^2 (modulo G)"""
    A,B,H=[],[],[]; hs=[2*np.pi/L*.66667 for L,_ in levels]
    for i,(L,ro) in enumerate(levels):
        a,b=reps(L); a,b=2*np.pi*a/L,2*np.pi*b/L; r=np.full(len(a),9.)
        for j in range(3):
            for u in (-1,0,1):
                for v in (-1,0,1): x=a-2*np.pi/3*j+2*np.pi*u; y=b-2*np.pi/3*j+2*np.pi*v; r=np.minimum(r,np.hypot(x,(y+x/2)*2/s3))
        ri=levels[i+1][1] if i+1<len(levels) else -1.; k=(r<=ro+hs[i])&(r>=ri-hs[i]); A.append(a[k]); B.append(b[k]); H.append(np.full(k.sum(),hs[i]))
    return np.concatenate(A),np.concatenate(B),np.concatenate(H)
class Fld:
    """values and radii at the points of polynomials in s (|s| <= 1) of coefficient arrays A[j] (..,n,n); x-derivatives taken on the coefficients"""
    def __init__(s,pts): s.pa,s.pb,s.h=pts; s.t={}
    def tab(s,m):
        if m not in s.t:
            r=np.arange(-m,m+1); s.t[m]=(np.exp(1j*np.outer(r,s.pa)),np.exp(1j*np.outer(r,s.pb)),1j*(r[:,None]-r[None]/2)*np.ones((2*m+1,2*m+1)),1j*s3/2*r[None]*np.ones((2*m+1,1)),np.sqrt(r[:,None]**2-r[:,None]*r[None]+r[None]**2.))
        return s.t[m]
    def ev(s,c):
        m=(c.shape[-1]-1)//2; Ea,Eb=s.tab(m)[:2]; sh=c.shape[:-2]; c=c.reshape((-1,)+c.shape[-2:]); o=np.empty((len(c),len(s.pa)))
        for i,x in enumerate(c): o[i]=np.einsum('mp,mp->p',Ea,x@Eb).real
        return o.reshape(sh+(-1,))
    def __call__(s,A,al=(),der=True):
        """-> value array (..,points), radius (points): Euclidean (Frobenius) norm over all leading indices"""
        m=(A[0].shape[-1]-1)//2; _,_,k1,k2,ak=s.tab(m); f=1.
        for q in al: f=f*(k1 if q==1 else k2)
        A=[a*f for a in A]; ax=tuple(range(A[0].ndim-2)); l1=lambda c,j=0:(np.sqrt((abs(c)**2).sum(ax))*ak**j).sum()*UPR; n2=lambda v:(v*v).sum(ax) if ax else v*v
        v=s.ev(A[0]); r=s.h*np.sqrt(n2(s.ev(A[0]*k1))+n2(s.ev(A[0]*k2)))+s.h**2/2*l1(A[0],2)+1e-12*l1(A[0])
        if len(A)>1: r=r+np.sqrt(n2(s.ev(A[1])))+s.h*l1(A[1],1)+sum(l1(a) for a in A[2:])
        return v,r*UPR
def shift(c,u0,hu):                                          # polynomial sum c_p u^p -> powers of s, u = u0 + hu s
    P=len(c)-1; from_=[np.zeros_like(c[0]) for _ in range(P+1)]
    from math import comb
    for p in range(P+1):
        for j in range(p+1): from_[j]=from_[j]+c[p]*(comb(p,j)*u0**(p-j)*hu**j)
    return from_
def ddt(A,ht): return [j*A[j]/ht for j in range(1,len(A))] or [0*A[0]]
fro=lambda v:np.sqrt((v*v).reshape((-1,v.shape[-1])).sum(0))
opn_=lambda A:np.linalg.norm(np.moveaxis(A,-1,0),2,axis=(-2,-1))
class Cells:
    """list of t-cells; for each the polynomials (in s) of y^ , y_1 (F_1), N, g"""
    def __init__(s,sub=2):
        import mid_cert; q=np.load(SCR+'fhat.npz'); J=dict(np.load(SCR+'joints.npz')); assert np.array_equal(J['ed'],q['ed']); s.J=J; s.c,s.ed,s.cone,s.f,s.KF=q['c'],q['ed'],q['cone'],q['f'],int(q['KF']); s.D=mid_cert.load('mid_final.npz'); s.D2=mid_cert.load('mid_final2.npz'); s.kc=mid_cert.KC; s.tc=s.D.ed[s.kc]
        Z1,Z2=[pickle.load(open(SCR+'nodes_%s.pkl'%n,'rb')) for n in ('24_mid_final','40_mid_final2')]; s.g1,s.g2=Z1['g'],Z2['g']; s.gam=mid_cert.gamf; s.TS=s.ed[-1]; ne=len(s.ed)-1; s.L=[]
        s.L.append(('cone',-np.inf,s.ed[0]))
        for k in range(ne):
            n=max(1,int(np.ceil((s.ed[k+1]-s.ed[k])*6*sub/ (1 if s.ed[k]>s.tc-1e-9 else 3) -1e-6)))
            for j in range(n): h=(s.ed[k+1]-s.ed[k])/n; s.L.append((k,s.ed[k]+j*h,s.ed[k]+(j+1)*h))
        for k in range(len(s.D.ed)-1):
            if s.D.ed[k]>s.TS-1e-9:
                n=max(1,int(np.ceil((s.D.ed[k+1]-s.D.ed[k])*6*sub-1e-6)))
                for j in range(n): h=(s.D.ed[k+1]-s.D.ed[k])/n; s.L.append(('ser',s.D.ed[k]+j*h,s.D.ed[k]+(j+1)*h))
    def eps_poly(s,j,tc,ht,P=7): a=j*(LAM-1)*ht; e=(EPS*np.exp((LAM-1)*tc))**j; from_=[e]; [from_.append(from_[-1]*a/p) for p in range(1,P+1)]; return from_      # remainder < 1e-12 for ht <= 1/12 (added below)
    def get(s,i):
        k,t0,t1=s.L[i]; tc,ht=(t0+t1)/2,(t1-t0)/2
        if k=='cone': d=np.tensordot((-1.)**np.arange(s.c.shape[1]),s.c[0],1)-s.cone; y=[s.cone+d/2,d/2]; yt=[d/2,d/2]; ytt=yt; sg=(0.,np.exp(s.ed[0]-s.tc)); tc=t1
        elif k=='ser':
            ex=[s.eps_poly(j,tc,ht) for j in range(len(s.f))]; y=[sum(ex[j][p]*s.f[j] for j in range(len(s.f))) for p in range(8)]; yt=[sum((LAM-1)*j*ex[j][p]*s.f[j] for j in range(len(s.f))) for p in range(8)]; ytt=[sum(((LAM-1)*j)**2*ex[j][p]*s.f[j] for j in range(len(s.f))) for p in range(8)]
        else: h=s.ed[k+1]-s.ed[k]; y=shift(s.c[k],(2*tc-s.ed[k]-s.ed[k+1])/h,2*ht/h); yt=ddt(y,ht); ytt=ddt(yt,ht)
        if t1<=s.tc+1e-9:
            if k!='cone': sg=(np.exp(t0-s.tc),np.exp(t1-s.tc))
            sm,sr=(sg[0]+sg[1])/2,(sg[1]-sg[0])/2; li=lambda Y:[Y[0]+sm*(Y[1]-Y[0]),sr*(Y[1]-Y[0])]; F,N,g=[li(q) for q in (s.D.Fc,s.D.Nc,s.g1[[0,1+3*s.kc]])]; Ft,Nt=[[sm*(q[1]-q[0]),sr*(q[1]-q[0])] for q in (s.D.Fc,s.D.Nc)]; gam=(s.gam(s.tc),)*2; gp=0.; lay=0
        else:
            D=s.D; j=int(np.searchsorted(D.ed,tc))-1
            if D.ed[j]>5.5-1e-9: DD,G=s.D2,s.g2[1:]; j2=int(np.searchsorted(DD.ed,tc))-1
            else: DD,G,j2=D,s.g1[1:],j
            h=DD.ed[j2+1]-DD.ed[j2]; u0,hu=(tc-DD.ed[j2])/h,ht/h; po=lambda Y:shift([np.tensordot(DD.Ci[p],Y[3*j2:3*j2+4],1) for p in range(4)],u0,hu); F,N,g=po(DD.F),po(DD.N),po(G); Ft,Nt=ddt(F,ht),ddt(N,ht); T=[s.gam(x) for x in np.linspace(t0-.02,t1+.02,9)]; gam=(min(T)-.002,max(T)+.002); gp=.35/np.cosh(max(0.,abs(tc+1)-ht)/2)**2+(.03 if t1>4 and t0<5 else 0.); lay=int(t1>35/6+1e-9)
        J=s.J; err=1e-14+float(J['err_el'][0] if k=='cone' else (J['err_el'][k] if k!='ser' else J['err_ser']+(J['err_E'] if t0<s.TS+float(J['LE'])-1e-9 else 0.)+max([x for a,b,x in zip(J['eq'],J['eq'][1:],J['err_q']) if a<t1-1e-9 and b>t0+1e-9],default=0.)))
        return dict(err=err,k=k,t0=t0,t1=t1,y=y,yt=yt,ytt=ytt,F=F,Ft=Ft,N=N,Nt=Nt,g=g,gam=gam,lay=lay,gp=gp)
def pad(c,m): M=(c.shape[-1]-1)//2; return np.pad(c,[(0,0)]*(c.ndim-2)+[(m-M,m-M)]*2)
def padd(A,B,sg=1.):
    n=max(len(A),len(B)); m=max((x.shape[-1]-1)//2 for x in (A[0],B[0])); z=np.zeros(A[0].shape[:-2]+(2*m+1,)*2,complex); return [(pad(A[j],m) if j<len(A) else z)+sg*(pad(B[j],m) if j<len(B) else z) for j in range(n)]
def consts(o,fl):
    """dictionary of the constants of the cell o (upper bounds; 'lo_' = lower bounds)"""
    E={}; y,yt,ytt=o['y'],o['yt'],o['ytt']; Y=padd(y,yt); Yt=padd(yt,ytt); hy=lambda *v:np.sqrt(sum(x*x for x in v))
    fy=lambda A,al=():(lambda q:(q[0],q[1]+o.get('err',0.)))(fl(A,al)); up=lambda A,al=():(lambda q:fro(q[0])+q[1])(fy(A,al)); y1,y2=[fy(y,(a,)) for a in (1,2)]; n1,n2=[fro(v)+r for v,r in (y1,y2)]; lo=[np.maximum(fro(v)-r,0) for v,r in (y1,y2)]; ny=hy(n1,n2); Ylo=hy(*lo); y11,y12,y22=[up(y,a) for a in ((1,1),(1,2),(2,2))]; d1,d2=hy(y11,y12),hy(y12,y22); dd=hy(d1,d2)
    lap=lambda A,al=():[a*-fl.tab((a.shape[-1]-1)//2)[4]**2 for a in A]; L1,L2=[up(lap(y),(a,)) for a in (1,2)]; dL=hy(L1,L2); vY=fy(Y); nY=fro(vY[0])+vY[1]; gY=hy(up(Y,(1,)),up(Y,(2,))); lY=up(lap(Y)); nYt=up(Yt); y1t,y2t=up(yt,(1,)),up(yt,(2,)); nyt=hy(y1t,y2t); gYt=hy(up(Yt,(1,)),up(Yt,(2,))); d1t,d2t=hy(up(yt,(1,1)),up(yt,(1,2))),hy(up(yt,(1,2)),up(yt,(2,2)))
    L1t,L2t=[up(lap(yt),(a,)) for a in (1,2)]; dLt=hy(L1t,L2t); ddt_=hy(d1t,d2t); lYt=up(lap(Yt))
    # the linear theorem for F_1: frame, density
    N,rN=fl(o['N']); dN=[fl(o['N'],(a,)) for a in (1,2)]; Nt=fl(o['Nt']); g,rg=fl(o['g']); g=g.reshape(-1); glo,gup=(g-rg)*(1-1e-5),(g+rg)*(1+1e-5); assert glo.min()>0; F1,F2=[fl(o['F'],(a,)) for a in (1,2)]; nN=opn_(N)+rN
    S=con2(F1[0],F2[0]); M1=mm(np.swapaxes(N,0,1),mm(S,N)); Mi=np.moveaxis(np.linalg.inv(np.moveaxis(M1,-1,0)),0,-1); a_,b_=opn_(Mi),opn_(mm(Mi,np.swapaxes(N,0,1))); f1,f2=fro(F1[0]),fro(F2[0]); r1,r2=F1[1],F2[1]; dC=r1*(f2+r2)+f1*r2; dM=nN**2*dC+(nN+opn_(N))*rN*f1*f2; q=a_*dM; assert q.max()<1,('M1',q.max()); om=np.sqrt(gup)*(b_+a_*rN)/(1-q)*UPR
    kap,cd,cg=(KAPL,CDL,CGL) if o['lay'] else (.1,.04,.04); w0=np.sqrt(cd+.04*glo); z=np.zeros_like(N); f=np.sqrt(cg*2/s3); J=np.concatenate([np.concatenate([N/f,z,dN[0][0]/w0],1),np.concatenate([z,N/f,dN[1][0]/w0],1)],0); ia=opn_(J)+hy(rN/f,hy(dN[0][1],dN[1][1])/w0); gmax=max(abs(x) for x in o['gam'])
    zN=(nN**2/(kap*glo)+(opn_(Nt[0])+Nt[1]+gmax*nN)**2/(cd+.04*glo))*ny**2/2; c4=1/zN; w=np.sqrt(Ylo**2/2)        # varpi >= sqrt(c4) w ,  c4 = min over x
    sup=lambda x:float(x.max()*UPR); E.update(ia=sup(ia),ic=sup(np.sqrt(zN)),ib=sup(nN/w0),om=sup(om),gmax=gmax,gp=o['gp'])
    E.update(q1=sup(om*(gY*ny+nY*dd)),q2=sup(om*(lY*ny+2*gY*dd+nY*dL)),q3=sup(om*(n1*d2+n2*d1)/w),q4=sup(om*(L1*n2+2*d1*d2+n1*L2)/w),q5=sup(om*(nYt*ny+nY*nyt)),q6=sup(om*(y1t*n2+n1*y2t)/w),q7=sup(om*(gYt*ny+gY*nyt+nYt*dd+nY*hy(d1t,d2t))),q8=sup(om*(y1t*d2+n1*d2t+d1t*n2+d1*y2t)/w),q9=sup(om*n1*n2),q2t=sup(om*(lYt*ny+lY*nyt+2*gYt*dd+2*gY*ddt_+nYt*dL+nY*dLt)),q4t=sup(om*(L1t*n2+L1*y2t+2*d1t*d2+2*d1*d2t+y1t*L2+n1*L2t)/w))
    E.update(p1=sup(om*nY),p1d=sup(om*gY),p1dd=sup(om*lY),p1t=sup(om*nYt),p1td=sup(om*gYt),p1tdd=sup(om*lYt),p2td=sup(om*ddt_),p2tdd=sup(om*dLt),p2=sup(om*ny),p2d=sup(om*dd),p2dd=sup(om*dL),p2t=sup(om*nyt),wmin=float(w.min()),wmax=sup(ny/np.sqrt(2)),lx=sup(dd/Ylo),lt=sup(nyt/Ylo))
    # change of the linear operator F_1 -> F^ : operator norm of h -> om-weighted; dt-part and gradient part
    dF=padd(o['y'],o['F'],-1.); dY=padd(Y,padd(o['F'],o['Ft']),-1.); d1_,d2_=[fy(dF,(a,)) for a in (1,2)]; dy_=fy(dY); FY=fl(padd(o['F'],o['Ft'])); pre=np.sqrt(gup)*mm(Mi,np.swapaxes(N,0,1)); infl=(1+(a_*rN)/b_)/(1-q)
    D0=con2(d1_[0],y2[0])+con2(F1[0],d2_[0]); DA=-(con2(dy_[0],y2[0])+con2(FY[0],d2_[0])); DB=con2(dy_[0],y1[0])+con2(FY[0],d1_[0])      # psi(z,1,2), psi(Y,v1,y2)=-psi(v1,Y,y2), psi(Y,y1,v2)=psi(v2,Y,y1)
    # transversality (Lemma 7.1): smallest singular value of the 7 x 7 matrix (N orthonormalised, y_1/w, y_2/w, Y/|Y|)
    Q_,_=np.linalg.qr(np.moveaxis(N,-1,0)); V7=np.concatenate([Q_,np.stack([(y1[0]/w).T,(y2[0]/w).T,(vY[0]/fro(vY[0])).T],-1)],-1); sm=np.linalg.svd(V7,compute_uv=False)[:,-1]; sN=np.linalg.svd(np.moveaxis(N,-1,0),compute_uv=False)[:,-1]; rq=2*rN/(sN-rN)+hy(y1[1],y2[1])/w*3+2*vY[1]/fro(vY[0]); nYl=fro(vY[0])-vY[1]; assert (sm-rq).min()>0,('transversality',(sm-rq).min())
    E.update(nYlo=float(nYl.min()),cT=sup(1/(sm-rq)),ty=sup(gY/nYl),tyL=sup(lY/nYl),tyt=sup(nYt/nYl),tytd=sup(gYt/nYl),tytL=sup(lYt/nYl),tdL=sup(dL/w),tdt=sup(ddt_/w),tdLt=sup(dLt/w))
    pr=lambda A,B,a2,b2:A[1]*(fro(B[0])+B[1])+fro(A[0])*B[1]; r0=pr(d1_,y2,0,0)+pr(F1,d2_,0,0); rA=pr(dy_,y2,0,0)+pr(FY,d2_,0,0); rB=pr(dy_,y1,0,0)+pr(FY,d1_,0,0); omc=np.sqrt(gup)*b_
    E.update(D0=sup(infl*(opn_(mm(pre,D0))+omc*r0)/w),D1=sup(infl*(opn_(np.concatenate([mm(pre,DA),mm(pre,DB)],1))+omc*hy(rA,rB)))); E.update(cb=sup(1/w0))
    if o['lay']:                                              # layer: frame N + s(t) Delta, |Delta| <= 1.4e-4, |d Delta| <= .025, |s'| <= 24 (proof3.md, Section 3); F_1 - F <= 3e-10
        E['ia']+=.3; E['ic']*=1.01; E['ib']+=.01; dq=sup(np.sqrt(gup)*a_/(1-q)*1.4e-4)/E['om']; print('   layer: relative change of om %.1e'%dq,end=' ')
        for k in E:
            if k in ('om','D0','D1') or k[0] in 'qp': E[k]*=1+dq
        E['D0']+=1e-7; E['D1']+=1e-7; E['cT']*=1.01
    return E
if __name__=='__main__':
    i0,i1=int(sys.argv[1]),int(sys.argv[2]); C=Cells(int(sys.argv[3]) if len(sys.argv)>3 else 2); LV=(((300,99.),),((240,99.),(720,.9)),((240,99.),(720,.9),(1800,.35))); FL_=[Fld(points(x)) for x in LV]; print('cells %d, points'%len(C.L),[len(f.pa) for f in FL_],'covering radii',[f.h.min() for f in FL_],flush=True); R=[]
    for i in range(i0,min(i1,len(C.L)-1)+1):
        t_=time.time(); o=C.get(i); fl=FL_[0 if o['t1']<-.5 else (1 if o['t1']<2.5 else 2)]; e=consts(o,fl); e['t0'],e['t1']=o['t0'],o['t1']; R.append(e)
        print('%d %s t %.3f..%.3f '%(i,o['k'],o['t0'],o['t1'])+' '.join('%s %.3g'%(a,e[a]) for a in ('ia','ic','ib','om','q1','q2','q3','q4','q5','q6','q9','p1','p2','wmin','lx','lt','D0','D1'))+'  %.0fs'%(time.time()-t_),flush=True)
        np.savez(SCR+'const_mid_%d_%d.npz'%(i0,i1),**{a:np.array([x[a] for x in R]) for a in R[0]})
