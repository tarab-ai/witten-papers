# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""Outer end t >= T2, all slopes eps <= eps0 = eps(T2): from the certified inequalities (outer_cert.py) and the enclosed ring constants (outer_const.py)
to the slice inequality for the TRUE linearised operator (proof2.md, Section 2.4-2.6).  All steps are upper bounds; the factor UP covers the rounding of the
few hundred operations.   usage: [KAP1=.04] python outer_final.py T2 [data file]   (KAP1: share of int <G w_t,w_t> kept in class S; default .001)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from outer_const import *
UP=1+1e-8; EPS=.40925; KAP1=float(os.environ.get('KAP1','.001'))
def outside(F,R1,eps0,L=2400):
    """sup over the points of T^2 at distance >= R1 from the three cores (and over T^2 for the last six: g^(1/2), n0, |psi|, max|psi_al|, m, sqrt b)"""
    h=2*np.pi/L; dl=.6667*h; A=np.arange(L)*h; res=np.zeros(13)
    for i in range(0,L,200):
        B=A[i:i+200]; f=fields(F,A,B,dl); r=np.full((L,len(B)),9.)
        for q in range(3):
            for u in (-1,0,1):
                for v in (-1,0,1): da=A[:,None]-2*np.pi*q/3-2*np.pi*u; db=B[None,:]-2*np.pi*q/3-2*np.pi*v; r=np.minimum(r,np.hypot(da,(db+da/2)*2/s3))
        ml,mh=f['m']; Xl,Xh=f['X']; n11,gb,q_,psi,Psi=[f[k][1] for k in ('n11','gb','q','psi','Psi')]; k=r+dl>=R1; e=eps0; C2=Psi+.5*LAM*(LAM+1)*mh*psi*UP      # |dbar chi| <= m C2
        dch=gb                                                                     # |grad b| ; |grad b|/sqrt b <= 2 |grad chi|
        gx=2*np.minimum(gb/(2*np.maximum(Xl,1e-9)),f['dchi'])
        with np.errstate(all='ignore'):
            G=ml**2+(e*Xl)**2; z=LAM*mh*psi/2; x=1/(1+ml**2/(e*Xh)**2); tl=.5*e*LAM*psi
            out=[e*e*(2*Xh**2*n11/ml+gb)/ml**3, e*(2*Xh*n11/ml+gx)/ml**2, e*e*(2*Xh*C2+2*Xh**2)/ml**2, e*e*Xh*(q_+1.4143*mh*Xh)/ml**2, e*C2/ml, e*(q_+1.4143*mh*Xh)/ml, e*Xh/ml**2]
            glob=[1.4143*LAM*e*e*psi*Psi*(1+tl)/np.sqrt(G), x*(2*tl+tl*tl)+e*e*(2*z*Xh+z*z)*(1+tl)**2/G,psi,Psi,mh,Xh]
        res=np.maximum(res,[np.where(k,o,0).max() for o in out]+[g.max() for g in glob])
    return res*UP
def disc(rings,R1,R,eps0,F2,Mann,ths=(.1,.15,.2,.3,.4,.6)):
    """bounds of B_v^2, B_h^2 on the discs r <= R1, for ALL eps <= eps0 :  F2 = bound of int beta b |f|^2 over r <= R,  Mann = bound of int_{R1<r<R} b|xi|^2.
    B_v^2 <= (1+th) J_v F2 + (1+1/th) W_v ..,  J_v = sup_eps int_0^R1 (r kappa')^2 b x^2 beta^2 K dr/r ,  B_h: x beta^3 instead of x^2 beta^2 ;
    K(r) = 1/(2 bmin) (1-r^2/R^2) + eps^2/(6 cR^2 r^4)  bounds int_r^R (r/s)^2 ds/(s beta b)  and  int_0^r (s/r)^10 ds/(s beta b)  [ 1/10 <= (1-r^2/R^2)/2 for r <= R1 is checked ]"""
    ri=rings[rings[:,1]<=R1+1e-9]; upR=rings[rings[:,1]<=R+1e-9]; bmin,cR=upR[:,5].min(),upR[:,2].min(); assert (1-(R1/R)**2)/2>=.1
    sub=[]
    for q in ri:
        r0=max(q[0],.004); n=max(1,int(np.ceil(np.log(q[1]/r0)/.03))); e_=np.geomspace(r0,q[1],n+1)
        for u,v in zip(e_[:-1],e_[1:]): sub.append((u,v*(1+1e-12),q[2],q[3],q[5],q[6],(2*q[4]+q[7]*v)**2))
    u,v,cl,ch,bl,bh,kk=np.array(sub).T; L=np.log(v/u)
    def sums(e1,e2,k):                                        # eps in [e1,e2]; rings k
        x=1/(1+(cl*u*u)**2/(e2*e2*bh)); be=1/(1+e1*e1*bl/(ch*v*v)**2); Kr=(1-(u/R)**2)/(2*bmin)+e2*e2/(6*cR**2*u**4); w=kk*bh
        return np.array([(w*x*x*be*be*Kr*L)[k].sum(),(w*x*be**3*Kr*L)[k].sum(),(w*x*x*be*be*(v*v-u*u)/2)[k].sum(),(w*x*be**3*(v*v-u*u)/2)[k].sum()])
    al=np.ones(len(u),bool); best=np.zeros(4); e2=eps0; r0=.004; q=ri[0]; k0=(2*q[4]+q[7]*r0)**2*q[6]
    while e2>eps0/40:                                         # down to eps0/40, ratio 0.97 ; the part r < 0.004 : beta <= ch^2 r^4/(eps^2 bl)
        e1=.97*e2; t=(q[3]**2/(e1*e1*q[5])); core=k0*np.array([t*t*(r0**8/8/(2*bmin)+e2*e2/(6*cR**2)*r0**4/4),t**3*(r0**12/12/(2*bmin)+e2*e2/(6*cR**2)*r0**8/8),t*t*r0**10/10,t**3*r0**14/14]); best=np.maximum(best,sums(e1,e2,al)+core); e2=e1
    # eps <= e2 : closed form on r <= 0.2 (x <= la a/(y+a), beta <= y/(y+a), y = r^4/eps^2, integrals 1/24, 1/12, 1/12, 1/24), rings beyond
    I=ri[ri[:,1]<=.2+1e-9]; A,a=I[:,6].max()/I[:,2].min()**2,I[:,5].min()/I[:,3].max()**2; la=A/a; lb=1/cR**2/a; w=(2*I[:,4]+I[:,7]*I[:,1]).max()**2*I[:,6].max(); sa=e2*np.sqrt(a)
    cf=w*np.array([la**2/48/bmin+lb/6*la**2/12,la/24/bmin+lb/6*la/24,la**2*sa*np.pi/16,la*sa*np.pi/8]); out=u>=.2-1e-9
    best=np.maximum(best,cf+sums(0.,e2,out)); c_=2/(R*R-R1*R1)/R1**2/bmin*Mann; disc.J=best
    return tuple(min(((1+th)*best[i]*F2+(1+1/th)*best[i+2]*c_)*UP for th in ths) for i in (0,1))
def final(rings,O,eps0,cls,kap,c,c0,d1,d2,kap1,R1,R,verbose=True):
    g=.15 if cls==1 else 1.85; K,G,P,Xm,Xp=[1/np.sqrt(v) for v in (kap,c,c0,d1,d2)]; Ri=rings[rings[:,1]<=R+1e-9]; bs=np.sqrt(Ri[:,5]); Q1=(Ri[:,8]+1.4143*Ri[:,11]).max(); Q2=((Ri[:,10]+.5*LAM*(LAM+1)*Ri[:,11]*Ri[:,9])/bs).max()
    F2=(K+Q2*G+Q1*P)**2; mR=(rings[(rings[:,0]>=R1-1e-9)&(rings[:,1]<=R+1e-9)][:,2]*rings[(rings[:,0]>=R1-1e-9)&(rings[:,1]<=R+1e-9)][:,0]**2).min(); Bv2,Bh2=disc(rings,R1,R,eps0,F2,(G/mR)**2)
    Bv,Bh=np.sqrt(Bv2)+O[0]*G,np.sqrt(Bh2)+O[1]*G
    du=K+Bv+(2*Q2+2)*Xm+O[2]*G+Q1*Xp+O[3]*P; Nv=np.sqrt(2*du**2+2*G**2)
    dh=K+Bh+(Q2/2+O[4])*G+(Q1/2+O[5])*P; Nh=np.sqrt(dh**2+2*G**2); psm,Psm,mm,Xmx=O[9:13]
    nd=(rings[rings[:,1]<=R+1e-9][:,3]*rings[rings[:,1]<=R+1e-9][:,1]**3).max()/3; assert nd<.7                       # |n - n0| <= int m dr on the discs: the part of nu_h along n0 is <= |n - n0||nu_h|
    nuh=R/3/np.sqrt(1-nd*nd)*Nh+O[6]*G; Nu=.5*eps0*LAM*(psm*Nh+1.4143*(Psm+mm*psm)*nuh)
    e=O[7]*(Nv+Nu); n0=O[8]; E=(n0*K+e)/(1-n0); a=1+2*g*eps0*Xmx*P; A=K+g*G+E; mar=1-2*a*E-kap1*A**2
    if verbose: print('class %d: Q1 %.3f Q2 %.3f  B_v %.2f B_h %.2f  |dbar nu| %.2f  |d(B1 w)| <= %.2f |d u2| <= %.2f |d nu_h| <= %.2f (times q^(1/2)); sup g^(1/2) %.4f n0 %.4f ; |G^(1/2)(A-A_m)| <= %.3f, a %.3f, |G^(1/2)(A+gam)| <= %.2f :  Q_true >= %.4f q'%(cls,Q1,Q2,Bv,Bh,du,Nv,Nu,Nh,O[7],n0,E,a,A,mar))
    return mar
if __name__=='__main__':
    T2=float(sys.argv[1]); nm=sys.argv[2] if len(sys.argv)>2 else 'outer_data48.npz'; F=Fun(nm,int(sys.argv[3]) if len(sys.argv)>3 else 44); rings=np.load(SCR+'outer_const.npz')['rings']; eps0=EPS*np.exp((LAM-1)*T2)*UP; print('T2',T2,'eps0 %.6f'%eps0)
    O=outside(F,1.2,eps0); print('R1 1.2 R 1.6  outside constants',' '.join('%.4g'%v for v in O))
    for cls,kap in ((1,.5),(-1,.06)): final(rings,O,eps0,cls,kap,.38,.45,1000,50,KAP1 if cls==1 else .001,1.2,1.6)          # constants certified by outer_cert.py (outer_cert.out)
