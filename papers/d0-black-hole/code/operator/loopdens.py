# Context (true and complete): pure mathematics and mathematical physics.
# Density of the winding loop with T inserted once (formula of winding.py), at one point, for real data with D<=9 directions, split by powers:
# terms[g,j,a,b] = coefficient with j powers of K, a powers of DK, b powers of E, for K and DK NOT normalised; total = sum terms * |K|^(-5-j-a).
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
import fast as F
from lean_symbol import *
from winding import wq, JJ9, scal, mul
from math import factorial,gamma
def terms(R,DR,DDR,Kt,At,insert=True):
    D=R.shape[0]; I=np.eye(D); K=np.asarray(Kt,float); A=np.asarray(At,float); X=(R,DR,DDR); out={}
    def T(p,deg):
        P=np.concatenate([np.asarray(p,float)[None],I])
        def tr(Y):
            for i in range(Y.ndim): Y=np.moveaxis(np.tensordot(P,Y,axes=(1,i)),0,i)
            return Y
        old=F.TOP; F.TOP=deg; r=symbol2({0:tuple(tr(t) for t in X)},want=(deg,))[0]; F.TOP=old
        return {k:v for k,v in r.items() if k[1]==deg}
    JD=JJ9[:D,:D]; RJ=con('abcd,cd->ab',{(0,0):R[...,None]},{(0,2):JD}); E=sc(1/64,con('ab,ab->',RJ,{(0,2):JD}))
    Ah={(0,2):ein('ab,abK->K',.5*A,-.25j*JD)} if np.abs(A).max()>0 else {}
    Ep=[scal(1.)];Ap=[scal(1.)]
    for b in range(4): Ep.append(mul(Ep[-1],E))
    for c in range(8): Ap.append(mul(Ap[-1],Ah) if Ah else {})
    def close(f,g,j,w=1.,wn=None):
        if not f: return
        for c in range(0,9-g):
            if (8-g-c)%2 or not Ap[c]: continue
            b=(8-g-c)//2
            if b>4: continue
            y=mul(Ap[c],Ep[b]) if c and b else (Ap[c] if c else Ep[b]); z=mul(f,y).get((0,16)) if y else None
            if z is not None: out[g,j,c,b]=out.get((g,j,c,b),0)+w*(wq if wn is None else wn)(c+j)*z[0]*(.5j)**j*(-1)**b/(factorial(c)*factorial(b))
    if not insert:      # loop without T: int ds/s s^(-11/2+b) exp(-K^2/4s) = Gamma((3+a)/2) (4/K^2)^((3+a)/2), a+2b=8 ; total = sum terms |K|^(-3-a)
        close(scal(1.),0,0,wn=lambda q:gamma((3+q)/2)*4**((3+q)/2)/(gamma(1.5)*8)); return out
    hasK=np.abs(K).max()>0; close(T(np.zeros(D),8),4,0)
    if hasK: close(T(K,6),3,1); close(T(K,4),2,2); t1=T(K,2); close(t1,1,3)
    for k in range(D):
        close(T(I[k],4),2,0,.5)
        if hasK: close(sc(.5,add((.5,T(K+I[k],2)),(.5,T(K-I[k],2)),(-1,t1))),1,1)
    Ric=ein('aiaj->ij',R); close(scal(.25*(ein('ij,ij->',Ric,Ric)+ein('aibj,aibj->',R,R)+ein('aibj,biaj->',R,R))),0,0)
    if hasK:
        HK=ein('aibj,a,b->ij',R,K,K); Y=ein('aibj,a->ibj',R,K); sy=Y+np.transpose(Y,(2,1,0))
        close(scal(ein('ij,ij->',HK,HK)),0,4); close(scal(.5*(2*ein('ij,ij->',HK,Ric)+ein('ibj,ibj->',sy,sy))),0,2)
    return out
def total(t,k,base=5): return sum(v*k**(-base-key[1]-key[2]) for key,v in t.items())
if __name__=='__main__':
    # agreement with winding.py on random Ricci-flat jets with random K, DK
    from jets import *; import jets as J, inspect, time
    from winding import density
    from cohom import eguchi_hanson
    (R,DR,DDR),K,A=eguchi_hanson(1.4); D=5; pad=lambda X:np.pad(X,[(0,D-4)]*X.ndim); rng=np.random.default_rng(1); K=rng.normal(size=D); A=rng.normal(size=(D,D)); A-=A.T; k=1.7
    t=time.time(); a=total(terms(pad(R),pad(DR),pad(DDR),K,A),k); t1=time.time()-t; b,_=density({0:(pad(R),pad(DR),pad(DDR))},K/k,{0:A/k}); print('loopdens',a,'winding',b/k**5,' relative difference %.1e  (%.1f s, %.1f s)'%(abs(a-b/k**5)/abs(a),t1,time.time()-t-t1))
