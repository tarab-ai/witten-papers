# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# N plane gravitons h_i = e_i e_i exp(i k_i x) with nilpotent labels; perturbative solution of Ricci=0; covariant curvature jets at x=0.
import numpy as np, itertools
ein=lambda *a:np.einsum(*a,optimize=True)
pc=lambda A:bin(A).count('1')
class W:    # field: dict mask -> array, each with the factor exp(i k_mask x)
    def __init__(s,ks,mx): s.k=ks; s.mx=mx; s.D=ks.shape[1]; s.K={A:sum((ks[i] for i in range(len(ks)) if A>>i&1),np.zeros(s.D,complex)) for A in range(1<<len(ks))}
    def mul(s,spec,a,b):
        o={}
        for A,x in a.items():
            for B,y in b.items():
                if A&B or pc(A|B)>s.mx: continue
                z=ein(spec,x,y); o[A|B]=o[A|B]+z if A|B in o else z
        return o
    def d(s,a): return {A:1j*np.multiply.outer(s.K[A],x) for A,x in a.items() if A}      # new index first
def lin(*F):
    o={}
    for c,f in F:
        for k,v in f.items(): o[k]=o[k]+c*v if k in o else c*v
    return o
tp=lambda f,p:{k:np.transpose(v,p) for k,v in f.items()}
def geometry(w,g):
    D=w.D; I=np.eye(D,dtype=complex); h={A:v for A,v in g.items() if A}
    gi={0:I}; term={0:I}; half={0:I}; cf=[1,-.5,3/8,-5/16,35/128,-63/256]
    for n in range(1,w.mx+1): term=w.mul('ab,bc->ac',term,h); gi=lin((1,gi),((-1)**n,term)); half=lin((1,half),(cf[n],term))
    dg=w.d(g); G1=lin((.5,tp(dg,(1,0,2))),(.5,tp(dg,(1,2,0))),(-.5,dg))   # Gamma_{s,mn} = (d_m g_ns + d_n g_ms - d_s g_mn)/2, index order s,m,n
    Ga=w.mul('rs,smn->rmn',gi,G1); dGa=w.d(Ga)                              # Gamma^r_mn
    GG=w.mul('rml,lns->rsmn',Ga,Ga)
    Ru=lin((1,tp(dGa,(1,3,0,2))),(-1,tp(dGa,(1,3,2,0))),(1,GG),(-1,tp(GG,(0,1,3,2))))  # R^r_{s mn}
    return gi,half,Ga,Ru
def ricci(Ru): return {A:ein('rsrn->sn',v) for A,v in Ru.items()}
def solve(ks,es,mx):
    w=W(ks,mx); D=w.D; g={0:np.eye(D,dtype=complex)}
    for i,e in enumerate(es): g[1<<i]=np.outer(e,e).astype(complex)
    iu=np.triu_indices(D)
    for m in range(2,mx+1):
        S=ricci(geometry(w,g)[3])
        for A in [A for A in range(1<<len(ks)) if pc(A)==m]:
            k=w.K[A]; s=S[A]                                   # linear Ricci: R1_sn = -1/2( k_s k^r h_rn + k_n k^r h_rs - k^2 h_sn - k_s k_n h)*(-1)... built numerically
            M=np.zeros((D*D,len(iu[0])),complex)
            for c,(a,b) in enumerate(zip(*iu)):
                h=np.zeros((D,D),complex);h[a,b]=h[b,a]=1; kh=k@h; M[:,c]=(.5*(-np.outer(k,kh)-np.outer(kh,k)+(k@k)*h+np.outer(k,k)*np.trace(h))).ravel()
            x,_,_,_=np.linalg.lstsq(M,-s.ravel(),rcond=1e-11); h=np.zeros((D,D),complex); h[iu]=x; h=h+h.T-np.diag(np.diag(h)); g[A]=h
    return w,g
def jets(w,g,order=2):
    gi,E,Ga,Ru=geometry(w,g); Rl=w.mul('ar,rsmn->asmn',g,Ru); Rl={A:v for A,v in Rl.items() if A}        # R_{asmn}, all coordinate indices down
    def cov(X):
        o=[(1,w.d(X))]; n=next(iter(X.values())).ndim; L='abcdefg'[:n]
        for i in range(n): o.append((-1,w.mul('zx'+L[i]+','+L.replace(L[i],'z')+'->x'+L,Ga,X)))
        return lin(*o)
    DR=cov(Rl); DDR=cov(DR)                                     # DDR[m,n,abcd]=D_m D_n R
    def frame(X):
        n=next(iter(X.values())).ndim; L='abcdefg'[:n]
        for i in range(n): X=w.mul('x'+L[i]+','+L+'->'+L.replace(L[i],'x'),E,X)
        return X
    return frame(Rl),frame(DR),frame(DDR)
def newton(f,x,n=60):
    for _ in range(n):
        F=f(x); J=np.array([(f(x+1e-7*e)-F)/1e-7 for e in np.eye(len(x))]).T; x=x-np.linalg.lstsq(J,F,rcond=None)[0]
    return x
def kinematics(N,D,rng,size=.8):
    c=lambda *m:rng.normal(size=m)+1j*rng.normal(size=m)
    while True:
        P=c(N-1,D)*size/2; B=c(N,N-1,D)
        def f(x): k=P+np.tensordot(x,B,1); return np.r_[ein('ia,ia->i',k,k),k.sum(0)@k.sum(0)]
        x=newton(f,np.zeros(N,complex)); k=P+np.tensordot(x,B,1); k=np.vstack([k,-k.sum(0)])
        if np.abs(f(x)).max()<1e-12 and np.abs(k).max()<2.5*size and np.abs([ (k[i]+k[j])@(k[i]+k[j]) for i in range(N) for j in range(i)]).min()>.1*size**2: break
    es=[]
    for i in range(N):
        u,s,vt=np.linalg.svd(k[i][None]); M=vt[1:].conj().T; a,b=M@c(D-1),M@c(D-1); x=np.roots([b@b,2*a@b,a@a])[0]; e=a+x*b; es.append(e/np.abs(e).max())
    return k,np.array(es)
if __name__=='__main__':
    rng=np.random.default_rng(0); k,e=kinematics(5,5,rng); print('null: %.0e, sum: %.0e'%(np.abs(ein('ia,ia->i',k,k)).max(),np.abs(k.sum(0)).max()))
    w,g=solve(k,e,3); S=ricci(geometry(w,g)[3]); print('Ricci at order 1,2,3:',[float('%.1e'%max(np.abs(v).max() for A,v in S.items() if pc(A)==m)) for m in (1,2,3)])
    R,DR,DDR=jets(w,g); 
    print('Riemann symmetries (pair, cyclic, second Bianchi):',*['%.0e'%max(np.abs(f(A)).max() for A in R) for f in (lambda A:R[A]-R[A].transpose(2,3,0,1),lambda A:R[A]+R[A].transpose(0,2,3,1)+R[A].transpose(0,3,1,2),lambda A:DR[A]+DR[A].transpose(1,2,0,3,4)+DR[A].transpose(2,0,1,3,4))])
    c=lin(*[(1,w.mul('mna%s,%s->mnabcd'.replace('%s','z',1).replace('%s','zbcd',1),R,R))]) # [D_m,D_n]R_abcd = R_mnaz R_zbcd + ...
    for spec in ('mnbz,azcd->mnabcd','mncz,abzd->mnabcd','mndz,abcz->mnabcd'): c=lin((1,c),(1,w.mul(spec,R,R)))
    print('[D,D]R - R.R: %.0e  size %.1f'%(max(np.abs(DDR[A]-DDR[A].swapaxes(0,1)-c.get(A,0)).max() for A in DDR),max(np.abs(v).max() for v in c.values())))
