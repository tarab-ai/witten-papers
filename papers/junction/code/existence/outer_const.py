# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS upper and lower bounds of the functions of the outer end (proof2.md, Section 2.5) on rings around the core th = 0 (the three cores are
equivalent under G) and on the rest of T^2:   m = |n_1|, |n_11|, b = |chi|^2, |psi|, Psi = max|psi_al|, |q|, |grad b|.
n, psi: enclosures of outer_data.py.  Method: values at the points of a grid, plus  del |grad f| + (del^2/2) sup|D^2 f|  (del = covering radius), the sup of the
second derivatives by the sum of |coefficients||k|^j; for r <= rs: Taylor at the core, using that n - n0 has only the angular modes 3 mod 6
(so n_al = quadratic part + O(r^4)).  Orthonormal conformal coordinates x: (a,b) = (x1, -x1/2 + sqrt3 x2/2)."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.')); sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../local-model'))
import numpy as np
from base import PHI
SCR=__import__('os').environ.get('JSCR',str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/'); LAM=0.56970062421; s3=np.sqrt(3); UPP=1+1e-9
class Fun:
    """n (3-vector z = n[0]+i n[1], h = n[2]) and psi (4-vector: v, psi2 with psi2(th) = v(-th)) as coefficient arrays with radii"""
    def __init__(s,name='outer_data48.npz',box=44):
        o=np.load(SCR+name); M=int(o['M']); s.d=float(o['dele']); r=np.arange(-M,M+1); a,b=np.meshgrid(r,r,indexing='ij'); K=np.sqrt(a*a-a*b+b*b); wt=np.exp(s.d*K); box=min(box,M); cut=slice(M-box,M+box+1); ins=np.maximum(abs(a),abs(b))<=box
        cf=lambda c:np.conj(c[::-1,::-1]); re=lambda c:(c+cf(c))/2; im=lambda c:(c-cf(c))/2j; v=o['vb']; v2=v[::-1,::-1]
        s.n=np.array([re(o['z']),im(o['z']),re(-o['h'])]); s.p=np.array([re(v),im(v),re(v2),im(v2)]); tail=lambda c:(abs(c)*wt*~ins).sum()
        s.rn=(float(o['rz'])+float(o['rh'])+tail(s.n))*UPP+1e-13; s.rp=(2*float(o['rvb'])+tail(s.p))*UPP+1e-13; s.n,s.p=s.n[:,cut,cut],s.p[:,cut,cut]; s.r=np.arange(-box,box+1); s.K=K[cut,cut]
        s.k1=(a-b/2)[cut,cut]; s.k2=(s3/2*b)[cut,cut]
    def err(s,j,which): # sup of a j-th derivative of the error function: rho * sup |k|^j e^{-d|k|}
        return (s.rn if which=='n' else s.rp)*((j/(np.e*s.d))**j if j else 1.)*UPP
    def sup(s,which,j): # sup of the Euclidean norm of the vector of j-th derivatives in any fixed direction
        c=s.n if which=='n' else s.p; return ((np.sqrt((abs(c)**2).sum(0))*s.K**j).sum()+s.err(j,which))*UPP
    def ev(s,which,A,B,al): # values on the product grid A x B
        c=s.n if which=='n' else s.p; f=1.
        for q in al: f=f*1j*(s.k1 if q==1 else s.k2)
        return (np.exp(1j*np.outer(A,s.r))@(c*f)@np.exp(1j*np.outer(s.r,B))).real
no=lambda v:np.sqrt((v*v).sum(0))
CL=np.zeros((3,4,4))                                          # Clifford matrices c(x), c(y), c(h) on (Re u1, Im u1, Re u2, Im u2), determined below from the flat equation
def cliff():
    cl=[1j*np.array([[0,1],[1,0]]),np.array([[0,1],[-1,0]],complex),np.diag([-1j,1j])]; P=np.zeros((4,4)); P[0,0]=P[1,2]=P[2,1]=P[3,3]=1     # (Re,Im) blocks -> interleaved
    for i,M in enumerate(cl): R=np.block([[M.real,-M.imag],[M.imag,M.real]]); CL[i]=P@R@P
cliff(); cm=lambda n,w:np.einsum('ixy,ijk,kxy->jxy',n,CL,w)
def fields(F,A,B,dl):
    """interval bounds on the balls of radius dl around the grid points"""
    n,n1,n2,n11,n12=[F.ev('n',A,B,q) for q in ((),(1,),(2,),(1,1),(1,2))]; p,p1,p2,p11,p12,p22=[F.ev('p',A,B,q) for q in ((),(1,),(2,),(1,1),(1,2),(2,2))]
    J=lambda w:cm(n,w); sn=[F.sup('n',j) for j in range(5)]; sp=[F.sup('p',j) for j in range(5)]; en=[F.err(j,'n') for j in range(5)]; ep=[F.err(j,'p') for j in range(5)]
    var=lambda g,D2,e:(dl*g+dl*dl/2*D2+e)*UPP                    # |f(x) - f(x_i)|
    m=no(n1); dm=np.hypot(no(n11),no(n12)); vm=var(dm,sn[3],en[1]); chi=(p1-J(p2))/2; dp=[np.hypot(no(p11),no(p12)),np.hypot(no(p12),no(p22))]; dchi=(dp[0]+dp[1]+m*no(p2))/2
    D2chi=(sp[3]+sp[3]+2*sn[1]*sp[2]+sn[2]*sp[1])/2; X=no(chi); vX=var(dchi,D2chi,ep[1]+sn[0]*ep[1]+en[0]*sp[1]); q=no(p11-p22-2*J(p12))/2; vq=dl*(2*sp[3]+sn[1]*sp[2])+2*ep[2]+en[0]*sp[2]
    P2_=no(p2)+dl*sp[2]; n11_=no(n11); n111,n112=F.ev('n',A,B,(1,1,1)),F.ev('n',A,B,(1,1,2)); v11=var(np.hypot(no(n111),no(n112)),sn[4],en[2]); c1=(p11-J(p12)-cm(n1,p2))/2; c2=(p12-J(p22)-cm(n2,p2))/2; gb=2*np.hypot((chi*c1).sum(0),(chi*c2).sum(0)); dcl=dchi+dl*D2chi; D2l=sp[3]+(2*(m+vm)*sp[2]+(dm+dl*sn[3])*P2_)/2; vgb=2.83*dl*(dcl**2+(X+vX)*D2l)+20*(ep[2]+en[1]*sp[1]+ep[1]*sp[2])     # |D^2 b| <= 2(|D chi|^2 + |chi||D^2 chi|)
    P1,P2=no(p1),no(p2); 
    flat=no(LAM*m*m*J(p)+cm(n1,p1)+cm(n2,p2)).max()
    return dict(m=(np.maximum(m-vm,0),m+vm),X=(np.maximum(X-vX,0),X+vX),q=(None,q+vq),n11=(None,n11_+v11),dchi=dcl,gb=(None,gb+vgb),psi=(None,no(p)+var(np.hypot(P1,P2),sp[2],ep[0])),Psi=(None,np.maximum(P1+var(dp[0],sp[3],ep[1]),P2+var(dp[1],sp[3],ep[1]))),flat=flat)
if __name__=='__main__':
    F=Fun(); print('radii: n %.1e psi %.1e   sup|D^j n|, j=1..5:'%(F.rn,F.rp),['%.3g'%F.sup('n',j) for j in range(1,6)],' psi:',['%.3g'%F.sup('p',j) for j in range(5)]); out=[]
    # core: r <= rs
    rs=.02; z=np.zeros(1); q11,q12,q22=[F.ev('n',z,z,(1,)+a)[:,0,0] for a in ((1,1),(1,2),(2,2))]      # third derivatives of n at 0: n_1 = (1/2) sum q_ij x_i x_j + R, |R| <= r^4/24 sup|D^5 n|
    c0=np.sqrt((q11**2).sum())/2; dev=max(abs(np.sqrt(((q11*np.cos(t)**2+2*q12*np.cos(t)*np.sin(t)+q22*np.sin(t)**2)**2).sum())/2-c0) for t in np.linspace(0,np.pi,50)); e3=F.err(3,'n'); D5=F.sup('n',5); R4=D5*rs*rs/24+e3
    print('core: m/r^2 in [%.5f,%.5f] for r <= %.2f (deviation from a pure mode %.1e); r|n_11|/m <= %.4f'%(c0-R4,c0+R4,rs,dev,(2*c0+D5*rs*rs/6+e3)/(c0-R4)))
    rows=[(0,rs,c0-R4,c0+R4,(2*c0+D5*rs*rs/6+e3)/(c0-R4))]
    def patch(r0,r1,h):
        res=None; L=int(np.ceil(r1/h))+2; xa=np.arange(-L,L+1)*h; w=int(np.ceil(1.1548*r1/h))+2; st=400; xb=np.arange(-w,w+1)*h
        for i in range(0,len(xb),st):
            B=xb[i:i+st]; A=np.arange(-w,w+1)*h; f=fields(F,A,B,.6667*h); X1=A[:,None]; X2=(B[None,:]+A[:,None]/2)*2/s3; r=np.hypot(X1,X2); k=(r>=r0-.67*h)&(r<=r1+.67*h)
            if not k.any(): continue
            r=np.clip(r[k],max(r0,1e-9),r1); dl=.6667*h; g=lambda n_,j:f[n_][j][k]; rl,rh=np.maximum(r-dl,1e-9),r+dl; ml,mh,Xl,Xh=g('m',0),g('m',1),g('X',0),g('X',1)
            v=np.array([-(ml/rh**2).min(),(mh/rl**2).max(),(rh*g('n11',1)/ml).max(),-(Xl**2).min(),(Xh**2).max(),(g('gb',1)/Xl**2).max(),(g('q',1)/Xl).max(),(g('psi',1)).max(),g('Psi',1).max(),mh.max()]); res=v if res is None else np.maximum(res,v)
        res[[0,3]]*=-1; return res
    rings=[(.0,.02,.0005),(.02,.05,.0001),(.05,.1,.0002),(.1,.2,.0005),(.2,.4,.001),(.4,.6,.0015),(.6,.8,.0015),(.8,1.,.002),(1.,1.2,.002),(1.2,1.4,.002),(1.4,1.6,.002)]
    print('ring            m/r^2 min   max    r|n11|/m   b min   b max   |grad b|/b  |q|/sqrt b  |psi|   Psi    m max')
    for r0,r1,h in rings:
        with np.errstate(all='ignore'): v=patch(r0,r1,h)
        if r0==0: v[0],v[1],v[2]=rows[0][2:]
        out.append([r0,r1]+list(v)); print('[%.2f,%.2f]'%(r0,r1),' '.join('%9.4f'%x for x in v),flush=True)
    np.savez(SCR+'outer_const.npz',rings=np.array(out))
