# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Order R^2. 1. exact operator K = K_L x K_R on the 256 states (two soft gravitons h=eps eps, two hard states), gauge invariance;
# 2. the supertrace over the 256 states: Str K=0, Str K12.V3=0, Str K12.K34 = s^4 K(1,2,3,4) (the state sum used in the winding triangle);
# 3. the leading symbol of K in the spin variables against the R^2 part of T(theta) of fast.py, degree by degree.
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from fast import *
rng=np.random.default_rng(11)
c=lambda m:rng.normal(size=m)+1j*rng.normal(size=m)
def null_perp(vs,m=8):    # null vector in C^m orthogonal to vs (bilinear form)
    A=np.array(vs).reshape(len(vs),m); u,s,vt=np.linalg.svd(A); N=vt[len(vs):].conj().T if len(vs) else np.eye(m)
    a=N@c(N.shape[1]); b=N@c(N.shape[1]); # a+x b null
    x=np.roots([b@b,2*a@b,a@a])[0]; return a+x*b
k1,k2=null_perp([]),null_perp([]); k1/=3;k2/=3
e1=null_perp([k1]);e2=null_perp([k2]); e1/=3;e2/=3
E1,E2=c(2)/2; w=.7+.3j                # eps_+ components; omega = p.k1 = -p.k2 at leading order
# ---- 1. exact operators. 8v+8s: J_V and J_S, J^{ab}=1/2 gamma^{ab} on spinors of one chirality
g8=g[:8]; chi=g[8]; PL=np.linalg.eigh(chi)[1]; assert np.allclose(np.diag(PL.T@chi@PL),[-1]*8+[1]*8)
def reps(s):   # s=0: chirality -, s=1: chirality +
    JV=np.zeros((8,8,8,8)); 
    for a in range(8):
        for b in range(8):
            if a!=b: JV[a,b,a,b]=1; JV[a,b,b,a]=-1
    U=PL[:,8*s:8*s+8]; JS=.5*ein('xp,abxy,yq->abpq',U,g2[:8,:8],U); return JV,JS
def KL(lam,rep,e1=e1,E1=E1,e2=e2,E2=E2):
    s=2*k1@k2; t1=2*lam*w; t2=-t1-s; I=np.eye(8)
    f=lambda k,e:ein('ab,abxy->xy',np.outer(k,e)-np.outer(e,k),rep)
    X=lambda q:-(2*(lam*E1+q@e1)*I+f(k1,e1)); Y=lambda q:-(2*(lam*E2+q@e2)*I+f(k2,e2))
    return t2*Y(k1)@X(0*k1)+t1*X(k2)@Y(0*k2)-2*t1*t2*(e1@e2)*I
for s in (0,1):
    for nm,rp in zip(('8v','8s'),reps(s)):
        # gauge variation eps1 -> k1 (eps_+ -> omega)
        lam=5.; z=KL(lam,rp,e1=k1,E1=w); print('chirality',s,nm,' |K_L| =%.3g'%np.abs(KL(lam,rp)).max(),'  gauge variation of leg 1: %.1e'%np.abs(z).max())
# ---- 2. state sums. General soft gluons, exact 8x8 matrices; gravity = product of two copies
def chain():
    # k1+k2+k3+k4=0, all null, k_-=0; eps_i.k_i=0; omega_i=p.k_i with sum 0
    A=np.array([k1,k2]); S=(k1+k2)@(k1+k2)
    while True:
        k3=null_perp([]); # scale and adjust so that (k1+k2+k3)^2=0: S+2 k3.(k1+k2)=0
        k3=k3*(-S/(2*k3@(k1+k2)))
        if abs(k3).max()<5: break
    k4=-(k1+k2+k3); e3=null_perp([k3])/3; e4=null_perp([k4])/3; E3,E4=c(2)/2; w3=.4-.2j
    return k3,k4,e3,e4,E3,E4,w3
k3,k4,e3,e4,E3,E4,w3=chain(); print('kinematics: k4^2 = %.1e'%abs(k4@k4))
def Kpair(l,lp,w1,ka,ea,Ea,kb,eb,Eb,rep):
    # exact K_L for two gluons a,b absorbed by a hard state of transverse momentum l, p^+=1, k_+ components wa,wb (on-shell before and after)
    wa,wb=w1; s=2*ka@kb; t1=2*(wa*lp+l@ka); t2=2*(wb*lp+l@kb); I=np.eye(8); f=lambda k,e:ein('ab,abxy->xy',np.outer(k,e)-np.outer(e,k),rep)
    X=lambda q:-(2*(lp*Ea+q@ea)*I+f(ka,ea)); Y=lambda q:-(2*(lp*Eb+q@eb)*I+f(kb,eb))
    return t2*Y(l+ka)@X(l)+t1*X(l+kb)@Y(l)-2*t1*t2*(ea@eb)*I, s+t1+t2
def t8(F):
    tr=lambda *i:np.trace(np.linalg.multi_dot([F[j] for j in i])) if len(i)>2 else np.trace(F[i[0]]@F[i[1]])
    return 8*(tr(0,1,2,3)+tr(0,2,1,3)+tr(0,1,3,2))-2*(tr(0,1)*tr(2,3)+tr(0,2)*tr(1,3)+tr(0,3)*tr(1,2))
Fs=[np.outer(k,e)-np.outer(e,k) for k,e in ((k1,e1),(k2,e2),(k3,e3),(k4,e4))]
lp=3.1; l0=c(8)
# choose omega_1..4 (sum 0) so that l, l+k1+k2 are on shell: 2(w1+w2)lp + 2 l.(k1+k2) + s = 0
s12=2*k1@k2; W=-(s12+2*l0@(k1+k2))/(2*lp); w1=.7+.3j; ws=(w1,W-w1,w3,-W-w3); l2=l0+k1+k2
vals=[]
for s in (0,1):
    JV,JS=reps(s); tot=0; st1=0; st0=0
    for sg,rp in ((1,JV),(-1,JS)):
        a,c1=Kpair(l0,lp,ws[:2],k1,e1,E1,k2,e2,E2,rp); b,c2=Kpair(l2,lp,ws[2:],k3,e3,E3,k4,e4,E4,rp)
        tot+=sg*np.trace(b@a); st0+=sg*np.trace(a); st1+=sg*np.trace(a@ein('ab,abxy->xy',Fs[2],rp))
    vals.append(tot); print('chirality',s,': on-shell errors %.0e %.0e;  str K12 = %.1e, str K12 (f3.J) = %.1e, str K34 K12 / (s^2 t8F^4) = %.10f%+.0ej  (size of one term %.2g)'%(abs(c1),abs(c2),abs(st0),abs(st1),(tot/(s12**2*t8(Fs))).real,(tot/(s12**2*t8(Fs))).imag,abs(tot)))
print('gravity: product of the two chiralities: Str_256 K34 K12 / (s^4 (t8F^4)^2) =',np.round(vals[0]*vals[1]/(s12**4*t8(Fs)**2),10))
# general normalisation: hard limit K_L -> 2 (2 l.k)^2 eps1.eps2, so K(unit, K->(2l.k)^4) = K_L K_R/4 ; t8F^4 in the same unit:
# ---- 3. leading symbol
def sym_K(lam):
    s=2*k1@k2; t1=2*lam*w; F1=np.outer(k1,e1)-np.outer(e1,k1); F2=np.outer(k2,e2)-np.outer(e2,k2); C=F1@F2-F2@F1
    out=[]
    for sg in (-1,1):
        P=(np.eye(16)+sg*chi)/2; JJ=-.25j*gr.two(ein('xy,abyz,zw->abxw',P,g2[:8,:8],P))    # classical J^{ab} of one chirality
        f=lambda F:{(0,2):ein('ab,abK->K',F,JJ)}
        x=add((1,{(0,0):np.array([2*lam*E1])}),(1,f(F1))); y=add((1,{(0,0):np.array([2*lam*E2])}),(1,f(F2)))
        out.append(add((2*t1,f(C)),(-s,con(',->',x,y)),(-2*t1*(k1@e2),x),(2*t1*(k2@e1),y),(2*t1*t1,{(0,0):np.array([e1@e2])})))
    return con(',->',*out)
def wave(k,wk,e,E):
    K=np.r_[wk,k,0]; e=np.r_[E,e,0]; F=np.outer(K,e)-np.outer(e,K); R=.5*ein('ab,cd->abcd',F,F)
    return R,1j*ein('m,abcd->mabcd',K,R),-ein('m,n,abcd->mnabcd',K,K,R)
A=wave(k1,w,e1,E1);B=wave(k2,-w,e2,E2)
if __name__=='__main__':
    tot,pz,F=symbol({1:A,2:B}); Ks=sym_K(1.)
    print('H_ii:',{k:'%.0e'%np.abs(ein('iiK->K',v)).max() for k,v in F['H'].items()})
    for k in (0,2,4,6,8):
        T=tot[3,k]; z=Ks[0,k]; r=np.vdot(T,z)/np.vdot(T,T); print('degree %d in theta (p^%d): K_L K_R / T_12 = %.10f%+.1ej   rest %.1e   size %.3g'%(k,4-k//2,r.real,r.imag,np.abs(z-r*T).max(),np.abs(z).max()))
