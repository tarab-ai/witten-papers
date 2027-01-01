# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Six gravitons, no insertion: L8 = int sqrt(g) int d^16 theta E^4/24 against the zeta(3) term of the string amplitude. Expected -4^(-5) from N=4,5 (-4^-3, -4^-4).
import sys,time; sys.path.insert(0,__file__.rsplit('/',1)[0])
import fast as F
from fast import *; from waves import *; from strings import closed; from strings6 import closed6
F.MAXW=99
def l8(N,D,seed):
    rng=np.random.default_rng(seed); k,e=kinematics(N,D,rng); full=(1<<N)-1
    w,g=solve(k,e,N-3); S=ricci(geometry(w,g)[3]); ric=max(np.abs(v).max() for v in S.values()); R,DR,DDR=jets(w,g); a=closed(k,e) if N<6 else closed6(k,e)
    JJ=gr.two(g2[:D,:D]); Jf={(0,2):JJ}; RJ=con('abcd,cd->ab',{(A,0):v[...,None] for A,v in R.items()},Jf); E=sc(1/64,con('ab,ab->',RJ,Jf))
    pr=lambda X,Y,t:con(',->',X,Y,top=t); E2=pr(E,E,8);E4=pr(E2,E2,16); sq={0:1.+0j}
    for A in range(1,1<<N):
        if pc(A)==2 and N>=6:
            a_,b_=[1<<i for i in range(N) if A>>i&1]; sq[A]=np.trace(g[A])/2-.5*np.trace(g[a_]@g[b_])+.25*np.trace(g[a_])*np.trace(g[b_])
    v=sum(sq[B]*E4[full^B,16][0] for B in sq if (full^B,16) in E4)/24
    return v/a[1],E4[full,16][0]/24/a[1],ric,a
if __name__=='__main__':
    for N,D,seed in ((4,5,1),(5,5,4),(6,5,6),(6,5,16),(6,6,7)):
        t=time.time(); v,v0,ric,a=l8(N,D,seed); print('N=%d D=%d seed %d: L8/zeta3-term x (-4^%d) = %s   without sqrt(g) %s   Ricci %.0e  |a| %.1e %.1e  (%.0f s)'%(N,D,seed,N-1,np.round(-v*4**(N-1),9),np.round(-v0*4**(N-1),6),ric,abs(a[1]),abs(a[2]),time.time()-t),flush=True)
