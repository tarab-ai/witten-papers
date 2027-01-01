# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Tree amplitudes of closed superstrings for N gravitons h=e e at order zeta(3) and zeta(5): M = A^T S0 (1+2 zeta3 M3+2 zeta5 M5+..) A.
# A = gluon tree amplitudes (Berends-Giele); M3, M5 from the Drinfeld associator, arXiv:1304.7304 eq (10),(12),(27).
import numpy as np, itertools
from functools import lru_cache
def ym(order,k,e):     # colour-ordered amplitude, all momenta incoming, metric = delta (complex momenta)
    n=len(order); J={};P={}
    for i in range(n-1): J[i,i]=e[order[i]].astype(complex);P[i,i]=k[order[i]]
    br=lambda a,pa,b,pb:(2*(pb@a)*b-2*(pa@b)*a+(pa-pb)*(a@b))
    for L in range(1,n-1):
        for i in range(n-1-L):
            j=i+L; P[i,j]=P[i,i]+P[i+1,j]; v=0
            for m in range(i,j): v=v+br(J[i,m],P[i,m],J[m+1,j],P[m+1,j])
            for m in range(i,j):
                for l in range(m+1,j):
                    a,b,c=J[i,m],J[m+1,l],J[l+1,j]; v=v+2*(a@c)*b-(a@b)*c-(b@c)*a
            J[i,j]=v if L==n-2 else v/(P[i,j]@P[i,j])
    return J[0,n-2]@e[order[-1]]
# ---- zeta(3), zeta(5) coefficients of shuffle-regularised words (0=dz/z,1=dz/(1-z); convergent: 1...0), zeta2*zeta3 treated as independent
Z={'100':(1,0),'110':(1,0),'10000':(0,1),'11110':(0,1),'11000':(0,2),'11100':(0,2),'10100':(0,-5.5),'11010':(0,-5.5),'10010':(0,4.5),'10110':(0,4.5)}
def shuffles(a,b):
    if not a or not b: return [a+b]
    return [a[0]+x for x in shuffles(a[1:],b)]+[b[0]+x for x in shuffles(a,b[1:])]
@lru_cache(None)
def reg(w):           # (coefficient of zeta3, of zeta5)
    if set(w)<={'0'} or set(w)<={'1'}: return (0.,0.)
    if w[0]=='1' and w[-1]=='0': return tuple(map(float,Z.get(w,(0,0))))
    # divergent at 1: w=u 0 1^k ; 0 = (w without last 1) sh 1 - ... ; divergent at 0: w=0^k 1 u
    if w[-1]=='1':
        k=len(w)-len(w.rstrip('1')); u=w[:-1]; L=shuffles(u,'1'); m=L.count(w)       # u sh 1 = 0
        s=np.zeros(2)
        for x in L:
            if x!=w: s-=np.array(reg(x))
        return tuple(s/m)
    L=shuffles('0',w[1:]); m=L.count(w); s=np.zeros(2)
    for x in L:
        if x!=w: s-=np.array(reg(x))
    return tuple(s/m)
def phi(e0,e1,wt):    # coefficient of zeta_wt in the associator: sum of reversed words
    M=np.zeros_like(e0); E={'0':e0,'1':e1}
    for w in itertools.product('01',repeat=wt):
        c=reg(''.join(w))[0 if wt==3 else 1]
        if c: 
            P=np.eye(len(e0),dtype=complex)
            for x in reversed(w): P=P@E[x]
            M=M+c*P
    return M
def f4(a,b,k): return -(a**k+b**k-(a+b)**k)/k      # zeta_k coefficient (k odd) of Gamma(1+a)Gamma(1+b)/Gamma(1+a+b)
def e01(s):   # eq. (27) of 1304.7304, N=5; s[i,j]=s_ij, labels 1..5
    s12,s13,s23,s24,s34=s[1,2],s[1,3],s[2,3],s[2,4],s[3,4]; s123=s12+s13+s23; s234=s23+s24+s34
    e0=np.array([[s123,0,-s13-s23,-s12,-s12,s12],[0,s123,-s13,-s12-s23,s13,-s13],[0,0,s12,0,-s12,0],[0,0,0,s13,0,-s13],[0]*6,[0]*6],complex)
    e1=np.array([[0]*6,[0]*6,[s34,0,-s34,0,0,0],[0,s24,0,-s24,0,0],[s34,-s34,s23+s24,s34,-s234,0],[-s24,s24,s24,s23+s34,0,-s234]],complex); return e0,e1
def sij(k): N=len(k); return {(i+1,j+1):2*k[i]@k[j] for i in range(N) for j in range(N) if i!=j}
def Mmat(s,wt):
    out=[]
    for p in ({2:2,3:3},{2:3,3:2}):
        q=lambda i:p.get(i,i); t={(i,j):s[q(i),q(j)] for i in range(1,6) for j in range(1,6) if i!=j}; e0,e1=e01(t); P=phi(e0,e1,wt)[:2,0]; P[0]+=f4(t[1,2],t[2,3],wt); out.append(P if p[2]==2 else P[::-1])
    return np.array(out)
def closed(k,e):      # returns (gravity, zeta3, zeta5) coefficients
    N=len(k); s=sij(k); rng=np.random.default_rng(99)
    if N==4:
        A=ym((0,1,2,3),k,e); B=ym((0,1,3,2),k,e); m=s[1,2]*A*B; return np.array([m,m*f4(s[1,2],s[2,3],3),m*f4(s[1,2],s[2,3],5)])
    V=lambda e:np.array([ym((0,1,2,3,4),k,e),ym((0,2,1,3,4),k,e)]); U=lambda e:np.array([ym((0,1,2,4,3),k,e),ym((0,2,1,4,3),k,e)])
    Vs,Us=[],[]
    for _ in range(4):
        x=[]
        for i in range(N):
            u,_s,vt=np.linalg.svd(k[i][None]); x.append(vt[1:].conj().T@(rng.normal(size=k.shape[1]-1)+1j*rng.normal(size=k.shape[1]-1)))
        x=np.array(x); Vs.append(V(x));Us.append(U(x))
    BT,res,_,_=np.linalg.lstsq(np.array(Vs),np.array(Us),rcond=None); assert np.abs(np.array(Vs)@BT-np.array(Us)).max()<1e-8*np.abs(Us).max()
    S=np.array([[s[1,2]*(s[1,3]+s[2,3]),s[1,2]*s[1,3]],[s[1,2]*s[1,3],s[1,3]*(s[1,2]+s[2,3])]]); S0=S@BT.T
    M3,M5=Mmat(s,3),Mmat(s,5); A=V(e); closed.sym=[np.abs(X-X.T).max()/np.abs(X).max() for X in (S0,S0@M3,S0@M5)]
    return np.array([A@S0@A,A@S0@M3@A,A@S0@M5@A])
if __name__=='__main__':
    import sys; sys.path.insert(0,__file__.rsplit('/',1)[0]); from waves import kinematics
    rng=np.random.default_rng(4)
    for N in (4,5):
        k,e=kinematics(N,5,rng); a=closed(k,e); print('N =',N,' gravity, zeta3, zeta5 terms:',a)
        if N==5: print('  S0, S0 M3, S0 M5 symmetric to',closed.sym)
        e2=e.copy(); e2[0]=e2[0]+.7*k[0]; print('  gauge variation of leg 1 (relative):',np.abs(closed(k,e2)/a-1))
        p=rng.permutation(N); print('  permutation',p,'(relative change):',np.abs(closed(k[p],e[p])/a-1))
