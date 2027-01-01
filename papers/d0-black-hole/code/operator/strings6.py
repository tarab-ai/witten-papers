# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Six-point closed superstring tree at order zeta(3), zeta(5). The KZ matrices e0,e1 of arXiv:1304.7304 (only printed there for N=4,5)
# are derived here by linear algebra in the algebra of logarithmic forms: H = A^n/(omega ^ A^(n-1)); checked against the printed N=5 matrices.
import numpy as np, itertools, sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
from strings import ym, phi, f4, sij, e01, Mmat, closed
# points: label 1 -> 0, label N-1 -> 1, label 0 -> z0, labels 2..N-2 integrated. Fibration order: 1 < N-1 < 0 < 2 < 3 < ...
class Forms:
    def __init__(s,N): s.N=N; s.order=[1,N-1,0]+list(range(2,N-1)); s.rank={p:i for i,p in enumerate(s.order)}; s.memo={}
    def reduce(s,gens):    # product of dlog z_ab (list of pairs) -> dict basis monomial -> coeff. basis: each variable appears once as the higher point
        gens=tuple(tuple(sorted(x,key=lambda p:s.rank[p])) for x in gens)      # (low, high)
        if gens in s.memo: return s.memo[gens]
        r=s._red(gens); s.memo[gens]=r; return r
    def _red(s,gens):
        if any(s.rank[a]<2 and s.rank[b]<2 for a,b in gens): return {}          # dlog z_{1,N-1}=0
        if len(set(gens))<len(gens): return {}
        for i in range(len(gens)):
            for j in range(i+1,len(gens)):
                if gens[i][1]==gens[j][1]:   # dlog(z-a) dlog(z-b) = dlog(a-b) [dlog(z-b) - dlog(z-a)]
                    z=gens[i][1];a=gens[i][0];b=gens[j][0]; o={}
                    for c,(x,y) in ((1,((a,b),(b,z))),(-1,((a,b),(a,z)))):
                        g=list(gens); g[i]=x;g[j]=y
                        for k,v in s.reduce(g).items(): o[k]=o.get(k,0)+c*v
                    return {k:v for k,v in o.items() if v}
        p=sorted(range(len(gens)),key=lambda i:s.rank[gens[i][1]]); sg=round(np.linalg.det(np.eye(len(p))[p])) if p else 1
        return {tuple(gens[i] for i in p):sg}
def kz(N,s):   # s[i,j] for i,j in 1..N-1 ; returns e0,e1 with s_{0k}->0
    fo=Forms(N); var=list(range(2,N-1)); n=len(var)
    def build(eps):
        S=dict(s); 
        for t,k in enumerate(var): S[0,k]=S[k,0]=eps*(1+.3*t)
        pairs=[(a,b) for a,b in itertools.combinations([1,N-1,0]+var,2) if {a,b}!={1,N-1} and (a,b) in S]
        pr=[x for x in pairs if x[0] in var or x[1] in var]
        # relative forms A^m: fibration monomials in the variables only
        def basis(m):
            out=[]
            for sub in itertools.combinations(var,m):
                for low in itertools.product(*[fo.order[:fo.rank[v]] for v in sub]): out.append(tuple(zip(low,sub)))
            return out
        Bn=basis(n); ix={b:i for i,b in enumerate(Bn)}; E=[]
        for b in basis(n-1):
            v=np.zeros(len(Bn),complex)
            for x in pr:
                for k,c in fo.reduce((x,)+b).items():
                    if k in ix: v[ix[k]]+=c*S[x]          # monomials containing dlog z0 drop in the relative forms
            E.append(v)
        # basis of eq. (14)
        L=[]; 
        for nu in range(N-2,0,-1):
            for sg in itertools.permutations(var):
                q=dict(zip(var,sg)); m=lambda i:q.get(i,i)
                facs=[[(m(j),m(k)) for j in range(1,k)] for k in var if k<=nu]+[[(m(k),m(j)) for j in range(k+1,N)] for k in var if k>nu]
                L.append([(np.prod([S[x] for x in c]),c,sg) for c in itertools.product(*facs)])
        def orient(c,sg):     # s/z_ij with dz_2..dz_{N-2}: factor attached to variable k: dlog z_{jk} = dz_k/(z_k-z_j) = - dz_k / z_{jk}
            return c
        # function prod 1/z_{ab}; as a form relative to dz_2^...: each factor a->"its variable". 1/z_{jk} (k integrated for first type) 
        def form(c,nu,sg):    # list of (dlog, sign) in the order of variables 2..N-2
            fac={}
            q=dict(zip(var,sg))
            for (a,b),k in zip(c,[k for k in var if k<=nu]+[k for k in var if k>nu]):
                v=q[k]; o=a if b==v else b; fac[v]=((o,v),(-1 if b==v else 1))         # 1/z_{ov} = -1/(z_v-z_o);  1/z_{vo}=1/(z_v-z_o)
            sgn=1; g=[]
            for v in var: g.append(fac[v][0]); sgn*=fac[v][1]
            # but dlog z_{ov} contains dz_o as well; the wedge product of a chain gives exactly prod dz_v/(z_v-z_o) because the graph is a tree
            return tuple(g),sgn
        V=[];W=[[],[]]; c_=0
        for nu in range(N-2,0,-1):
            for sg in itertools.permutations(var):
                v=np.zeros(len(Bn),complex); w=[np.zeros(len(Bn),complex) for _ in (0,1)]
                for cf,c,_ in L[c_]:
                    g,sn=form(c,nu,sg)
                    for k,x in fo.reduce(g).items():
                        if k in ix: v[ix[k]]+=cf*sn*x
                    for x in pairs:
                        if 0 not in x: continue
                        for k,y in fo.reduce((x,)+g).items():     # monomials (a,0) first: dlog(z0-a) ^ rest
                            if k[0][1]==0: 
                                a=0 if k[0][0]==1 else 1; w[a][ix[k[1:]]]+=cf*sn*y*S[x]
                    for x in pr:
                        if 0 in x: continue
                        for k,y in fo.reduce((x,)+g).items():
                            if k[0][1]==0: a=0 if k[0][0]==1 else 1; w[a][ix[k[1:]]]+=cf*sn*y*S[x]
                V.append(v);W[0].append(w[0]);W[1].append(w[1]); c_+=1
        M=np.array(V+E).T; out=[]
        for a in (0,1):
            x,res,rk,_=np.linalg.lstsq(M,np.array(W[a]).T,rcond=1e-12); assert np.abs(M@x-np.array(W[a]).T).max()<1e-8,np.abs(M@x-np.array(W[a]).T).max(); out.append(x[:len(V)].T)
        return out
    A,B,C=build(.5),build(1.),build(1.5); lin=max(np.abs(A[i]+C[i]-2*B[i]).max() for i in (0,1)); kz.lin=lin
    return 2*A[0]-B[0],-(2*A[1]-B[1])       # dF/dz0 = (e0/z0 + e1/(1-z0)) F
def M6(s,wt):
    P3=list(itertools.permutations((2,3,4))); out=np.zeros((6,6),complex)
    for r,sg in enumerate(P3):
        q=dict(zip((2,3,4),sg)); m=lambda i:q.get(i,i); t={(i,j):s[m(i),m(j)] for i in range(1,7) for j in range(1,7) if i!=j}
        e0,e1=kz(6,{k:v for k,v in t.items() if 6 not in k}); row=phi(e0,e1,wt)[:6,0]
        m5=Mmat(t,wt)[0]                                           # five-point row with k_5=0: labels 1..4
        row=row.copy(); row[P3.index((2,3,4))]+=m5[0]; row[P3.index((3,2,4))]+=m5[1]
        for c,rho in enumerate(P3): out[r,P3.index(tuple(m(x) for x in rho))]+=row[c]
    return out
def closed6(k,e):
    s=sij(k); P3=list(itertools.permutations((2,3,4))); rng=np.random.default_rng(98); z=lambda p:[i-1 for i in p]
    V=lambda e:np.array([ym(z((1,)+p+(5,6)),k,e) for p in P3]); U=lambda e:np.array([ym(z((1,)+p+(6,5)),k,e) for p in P3]); Vs,Us=[],[]
    for _ in range(10):
        x=[]
        for i in range(6): u,_s,vt=np.linalg.svd(k[i][None]); x.append(vt[1:].conj().T@(rng.normal(size=k.shape[1]-1)+1j*rng.normal(size=k.shape[1]-1)))
        Vs.append(V(np.array(x)));Us.append(U(np.array(x)))
    BT,_,_,_=np.linalg.lstsq(np.array(Vs),np.array(Us),rcond=None); closed6.bcj=np.abs(np.array(Vs)@BT-np.array(Us)).max()/np.abs(Us).max()
    S=np.array([[np.prod([s[1,i]+sum(s[i,j] for j in a[:a.index(i)] if b.index(j)<b.index(i)) for i in a]) for b in P3] for a in P3]); S0=S@BT.T
    M3,M5=M6(s,3),M6(s,5); A=V(e); closed6.sym=[float('%.1e'%(np.abs(X-X.T).max()/np.abs(X).max())) for X in (S0,S0@M3,S0@M5)]
    return -np.array([A@S0@A,A@S0@M3@A,A@S0@M5@A])
if __name__=='__main__':
    from waves import kinematics
    rng=np.random.default_rng(4); k,e=kinematics(5,5,rng); s=sij(k); a=kz(5,{x:v for x,v in s.items() if 5 not in x}); b=e01(s)
    print('N=5: derived minus printed e0, e1: %.1e %.1e   linear in s_0k: %.1e'%(np.abs(a[0]-b[0]).max(),np.abs(a[1]-b[1]).max(),kz.lin))
    k,e=kinematics(6,6,rng); a=closed6(k,e); print('N=6: gravity, zeta3, zeta5 terms',a,'\n  relation between orderings %.1e; S0,S0M3,S0M5 symmetric to'%closed6.bcj,closed6.sym)
    e2=e.copy(); e2[0]=e2[0]+.7*k[0]; print('  gauge variation of leg 1 (relative):',np.abs(closed6(k,e2)/a-1)); p=rng.permutation(6); print('  permutation',p,np.abs(closed6(k[p],e[p])/a-1))
