# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Independent test of T beyond order R^2. Background X_9 x R^2 with K along a flat line (constant dilaton, no one-form).
# Winding loop with T inserted once, leading symbol: L12 = int d^16 theta [ T(p^0) E^2/2 - (1/12) sum_k T(p=e_k) E^3 + <T(p^4)> E^4/24 ], E=R_abcd J_ab J_cd/64;
# without insertion: L8 = int d^16 theta E^4/24. Compared with the zeta(5) and zeta(3) terms of the N-graviton string amplitude.
import sys,time; sys.path.insert(0,__file__.rsplit('/',1)[0])
import fast as F
from fast import *; from lean_symbol import symbol2; from waves import *; from strings import closed; from strings6 import closed6
def run(N,D,seed,mode='full'):
    rng=np.random.default_rng(seed); k,e=kinematics(N,D,rng); full=(1<<N)-1; F.MAXW=99
    order=N-3                                     # largest number of waves in one curvature factor
    w,g=solve(k,e,order); R,DR,DDR=jets(w,g); a=closed(k,e) if N<6 else closed6(k,e)
    JJ=gr.two(g2[:D,:D]); Jf={(0,2):JJ}
    RJ=con('abcd,cd->ab',{(A,0):v[...,None] for A,v in R.items()},Jf); E=sc(1/64,con('ab,ab->',RJ,Jf))
    pr=lambda X,Y,t:con(',->',X,Y,top=t)
    E2=pr(E,E,8);E3=pr(E2,E,12);E4=pr(E2,E2,16)
    # sqrt(g) up to two waves: exp(tr log g /2) ; first order vanishes (traceless waves)
    sq={0:1.+0j}
    for A,h in g.items():
        if A and pc(A)<=2: sq[A]=sq.get(A,0)+np.trace(h)/2
    for A in range(1,1<<N):
        if pc(A)==2 and N>=6:
            a_,b_=[1<<i for i in range(N) if A>>i&1]; sq[A]+=-.5*np.trace(g[a_]@g[b_])+.25*np.trace(g[a_])*np.trace(g[b_])
    tot16=lambda f:sum(sq[B]*f[full^B,16][0] for B in sq if (full^B,16) in f)
    L8=tot16(E4)/24
    def lcjets(p):                                # components with index 0 = contraction with p, transverse 1..D
        P=np.concatenate([np.asarray(p,complex)[None],np.eye(D)]); o={}
        def tr(X):
            for i in range(X.ndim): X=np.moveaxis(np.tensordot(P,X,axes=(1,i)),0,i)
            return X
        return {A:(tr(R[A]),tr(DR[A]),tr(DDR[A])) for A in R}
    T0,pz,_=symbol2(lcjets(np.zeros(D)),want=(8,),maxw=N-2)
    keep=lambda T,deg,f:{(A,k):v for (A,k),v in T.items() if k==deg and f(pc(A))}
    parts={}; run.pz={nm:tot16(pr(keep(v,8,lambda m:True),E2,16))/2 for nm,v in pz.items()}
    V8=keep(T0,8,lambda m:True); parts['T(p^0) E^2/2']=tot16(pr(V8,E2,16))/2
    if N>=5:
        s=0
        for i in range(D):
            Ti=symbol2(lcjets(np.eye(D)[i]),want=(4,),maxw=N-3)[0]; s=s+tot16(pr(keep(Ti,4,lambda m:True),E3,16))
        parts['-(1/12) sum T(e_k) E^3']=-s/12
    if N>=6:
        # <p^4> = (1/4)(3 pairings) ; T(p^4)=R_{a i b j}R_{c i d j} p_a p_b p_c p_d
        x=w.mul('aibj,aibj->',R,R);y=w.mul('aibj,biaj->',R,R); V0={(A,0):(.25*(x[A]+y[A])).reshape(1) for A in x}
        parts['<T(p^4)> E^4/24']=tot16(pr(V0,E4,16))/24
    return k,e,a,L8,parts
if __name__=='__main__':
    print('predicted quotient: 1/2')
    sel=[int(x) for x in sys.argv[1:]] or [4,5]
    for N,D,seed in ((4,5,1),(4,6,2),(5,4,3),(5,5,4),(5,6,5),(6,5,6),(6,6,7)):
        if N not in sel: continue
        t=time.time(); k,e,a,L8,P=run(N,D,seed); L12=sum(P.values())
        print('N=%d D=%d: L8/zeta3-term = %s   L12/zeta5-term = %s   quotient = %s   (%.0f s)'%(N,D,np.round(L8/a[1],10),np.round(L12/a[2],10),np.round(L12/a[2]/(L8/a[1]),9),time.time()-t))
        print('    sizes: zeta3-term %.1e, zeta5-term %.1e, L8 %.1e, L12 %.1e, largest piece of L12 %.1e'%(abs(a[1]),abs(a[2]),abs(L8),abs(L12),max(map(abs,list(P.values())+list(run.pz.values())))))
        for nm,v in P.items(): print('      ',nm,' / L12 =',complex(np.round(v/L12,6)),flush=True)
        print('       pieces of T(p^0) / L12:',{nm:complex(np.round(v/L12,5)) for nm,v in run.pz.items()},flush=True)
