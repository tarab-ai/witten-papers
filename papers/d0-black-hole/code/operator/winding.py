# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Winding loop with T inserted once, for a Killing vector K with transverse part Kt (unit: |K|=1) and rotation At_ab = D_a K_b/|K|:
#   p = i w l K/(2 s) + fluctuation <dp dp> = 1/(2s),  holonomy exp(w l (1/2) D_aK_b J^ab), exp(-s E).
# density = sum_q Gamma((5+q)/2) 4^((5+q)/2)/(Gamma(5/2) 4^(5/2)) D_q ; Gamma_12 = -8c zeta(5)(4 pi)^(-11/2) l^-5 Gamma(5/2) 4^(5/2) int sqrt(g) density.
# For Kt=0, At=0 this is L12 of loop_test.py.
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from lean_symbol import *
from math import gamma,factorial
wq=lambda q:gamma((5+q)/2)*4**((5+q)/2)/(gamma(2.5)*4**2.5)
JJ9=gr.two(g2)
def scal(x): return {(0,0):np.array([x])}
def mul(a,b,top=16): return con(',->',a,b,top=top)
def density(jets,Kt,At,maxw=99,dirs=None,full=0,verbose=None):
    """jets: mask -> (R,DR,DDR) transverse (Euclidean) components, D dimensions. Kt: array(D); At: dict mask -> array(D,D).
       dirs: list of (k, multiplicity) for the fluctuation sum (default all directions)."""
    D=next(iter(jets.values()))[0].shape[0]; I=np.eye(D); dirs=dirs or [(k,1) for k in range(D)]
    def lc(p):
        P=np.concatenate([np.asarray(p,complex)[None],I]); P=P.real if np.abs(P.imag).max()==0 else P
        def tr(X):
            for i in range(X.ndim): X=np.moveaxis(np.tensordot(P,X,axes=(1,i)),0,i)
            return X
        return {A:tuple(tr(x) for x in J) for A,J in jets.items()}
    cache={}
    def T(p,deg):
        k=tuple(np.round(np.asarray(p,complex),12)); 
        if k not in cache: cache[k]=symbol2(lc(p),maxw=maxw)[0]
        return {(A,d):v for (A,d),v in cache[k].items() if d==deg}
    JD=JJ9[:D,:D]; RJ=con('abcd,cd->ab',{(A,0):J[0][...,None] for A,J in jets.items()},{(0,2):JD}); E=sc(1/64,con('ab,ab->',RJ,{(0,2):JD}))
    Ah={(A,2):ein('ab,abK->K',.5*a,-.25j*JD) for A,a in At.items()}; Ah={k:v for k,v in Ah.items() if np.abs(v).max()>0}
    Epow=[scal(1.)]; Apow=[scal(1.)]
    for b in range(4): Epow.append(mul(Epow[-1],E) if E else {})
    for a in range(8): Apow.append(mul(Apow[-1],Ah) if Ah else {})
    hasK=np.abs(Kt).max()>0; out={}
    def close(f,g,j):   # f has degree 2g, j powers of (i/2) K already included as vector, sum over a+2b=8-g
        for a in range(0,9-g):
            if (8-g-a)%2: continue
            b=(8-g-a)//2
            if b>4 or not f: continue
            x=mul(Apow[a],Epow[b]) if a and b else (Apow[a] if a else Epow[b])
            if not x: continue
            z=mul(f,x).get((full,16))
            if z is not None: key=(g,j,a,b); out[key]=out.get(key,0)+wq(a+j)*z[0]*(.5j)**j*(-1)**b/(factorial(a)*factorial(b))
    Z=np.zeros(D); K=np.asarray(Kt,complex)
    close(T(Z,8),4,0)
    if hasK: close(T(K,6),3,1); close(T(K,4),2,2); close(T(K,2),1,3)
    for k,m in dirs:
        close(sc(.5*m,T(I[k],4)),2,0)
        if hasK:   # cubic: 3 T(K,e,e) = [T(K+e)+T(K-e)]/2 - T(K)
            close(sc(.5*m,add((.5,T(K+I[k],2)),(.5,T(K-I[k],2)),(-1,T(K,2)))),1,1)
    # degree 0: T=(p_a p_b R_aibj)^2
    R={A:J[0] for A,J in jets.items()}
    def b0(spec):
        o={}
        for A,x in R.items():
            for B,y in R.items():
                if A&B: continue
                o[(A|B,0)]=o.get((A|B,0),0)+np.array([ein(spec,x,y,K,K)]) if 'z' in spec else o.get((A|B,0),0)+np.array([ein(spec,x,y)])
        return o
    Ric={A:ein('aiaj->ij',x) for A,x in R.items()}
    def ricc(f):
        o={}
        for A,x in R.items():
            for B,y in R.items():
                if A&B: continue
                o[(A|B,0)]=o.get((A|B,0),0)+np.array([f(A,B)])
        return o
    HK={A:ein('aibj,a,b->ij',x,K,K) for A,x in R.items()}; HKe={A:ein('aibj,a->ibj',x,K) for A,x in R.items()}   # R_{K i b j}
    close(ricc(lambda A,B:.25*(ein('ij,ij->',Ric[A],Ric[B])+ein('aibj,aibj->',R[A],R[B])+ein('aibj,biaj->',R[A],R[B]))),0,0)
    if hasK:
        close(ricc(lambda A,B:ein('ij,ij->',HK[A],HK[B])),0,4)
        sym={A:x+np.transpose(x,(2,1,0)) for A,x in HKe.items()}                                   # H_ij(K,e_b)+H_ij(e_b,K)
        close(ricc(lambda A,B:.5*(ein('ij,ij->',HK[A],Ric[B])+ein('ij,ij->',Ric[A],HK[B])+ein('ibj,ibj->',sym[A],sym[B]))),0,2)
    return sum(out.values()),out
if __name__=='__main__':
    from waves import *; from strings import closed
    print('Four gravitons with components along the circle: density / (zeta5 string term), expected -0.0078125 for every kappa')
    for seed in (1,):
        rng=np.random.default_rng(seed); k,e=kinematics(4,5,rng); N=4
        # add a direction 6 (the circle direction e_9) to the polarisations: e.e=0 kept
        x=.6*rng.normal(size=4)+.3j*rng.normal(size=4); e6=[]
        for i in range(4):
            # solve (e_i + y f)^2 + x^2 = 0 with f orthogonal to k_i
            u,_,vt=np.linalg.svd(k[i][None]); f=vt[1:].conj().T@(rng.normal(size=4)+0j); y=np.roots([f@f,2*f@e[i],x[i]**2])[0]; e6.append(np.r_[e[i]+y*f,x[i]])
        e6=np.array(e6); k6=np.pad(k,((0,0),(0,1))); w,g=solve(k6,e6,1); R,DR,DDR=jets(w,g); J={A:(R[A],DR[A],DDR[A]) for A in R}; a=closed(k6,e6)[2]
        for kap_ in (0.,.5,1.7):
            K=np.zeros(6);K[5]=kap_; At={1<<i:.5j*kap_*(np.outer(k6[i],e6[i])-np.outer(e6[i],k6[i]))*e6[i][5] for i in range(4)}
            d,o=density(J,K,At,maxw=2,full=15); big=max(map(abs,o.values()))/abs(a)
            print('  seed %d kappa=%.1f: %s'%(seed,kap_,np.round(d/a,10)),'  terms (g,powers of K,powers of A,powers of E):',{k:float('%.1e'%abs(v/a)) for k,v in o.items() if abs(v/a)>1e-12},flush=True)
