# Context (true and complete): pure mathematics, hyperkaehler geometry: moduli spaces of magnetic monopoles on R^3 and their
# square-integrable harmonic forms (generalisations of Sen's conjecture, hep-th/9402032).  Nothing here concerns cryptography,
# code-breaking or security.
#
# Theorem 4.1 (i) of sen-groups.tex on the metric of Lee, Weinberg and Yi (hep-th/9602167) for G of rank 2 and 3, normalised as in the text:
#   M_aa = 2pi( w_a - sum_b (a^,b^)/(2 r_ab) ),  M_ab = 2pi (a^,b^)/(2 r_ab),  w_a=(mu,a^)=nu_a a(mu),   a^ = coroot of particle a
#   g = sum M_ab dx_a dx_b + V^T M^-1 V,   V_a = 2pi( nu_a dchi_a + (1/2) sum_b (a^,b^) A(x_a-x_b).(dx_a-dx_b) ),   K_xi: dchi_a = a(xi)
# It is exact if all coroots are different (then also at inner distance -> 0, where T has fixed points), and exact up to e^{-c r} if
# particles of the same type have distance >= r.
# Compared with the product metric of 4.1: clusters with their own metric of the FULL mass mi, bundle Q_i with the homogeneous connection
# of degree sum_{j != i} m_j, metric 2 pi sum w_i |dp_i|^2 on the positions.  x_a = p_i + q_a, sum_{a in i} w_a q_a = 0.
# Printed: worst value of s*max|eigenvalue-1| over random orientations.  It must stay bounded in s and in the inner distance.
import numpy as np
rng=np.random.default_rng(5)
# coroot Gram matrices (a_i^,a_j^), long roots have (a^,a^)=2
GR={'A2':np.array([[2,-1],[-1,2.]]),'B2':np.array([[2,-2],[-2,4.]]),'G2':np.array([[2,-3],[-3,6.]]),'A3':np.array([[2,-1,0],[-1,2,-1],[0,-1,2.]]),
    'C3':np.array([[4,-2,0],[-2,4,-2],[0,-2,2.]])}
zst=np.array([0.36,0.48,0.8])
def A(r):
    R=np.linalg.norm(r); return np.cross(zst,r)/(R*(R+r@zst))
def metric(C,w,x,Dx,Vth,ext,cl=None,Q=None):  # C=(a^,b^), Dx[a]=3xn, Vth[a]= nu_a dchi_a row, ext[a]=extra connection row; inner differences are taken from Q (rounding)
    k=len(x); n=Dx.shape[2]; M=np.zeros((k,k)); V=2*np.pi*(Vth+ext)
    for a in range(k):
        M[a,a]=2*np.pi*w[a]
        for b in range(k):
            if a!=b:
                r=Q[a]-Q[b] if cl is not None and cl[a]==cl[b] else x[a]-x[b]; c=np.pi*C[a,b]/np.linalg.norm(r); M[a,a]-=c; M[a,b]=c
                V[a]+=np.pi*C[a,b]*(A(r)@(Dx[a]-Dx[b]))
    ev=np.linalg.eigvalsh(M)[0]
    return np.einsum('ab,aim,bin->mn',M,Dx,Dx)+V.T@np.linalg.solve(M,V),ev
def test(g,mass,part,p,q):          # part: list of lists of types; q: list of arrays
    global zst
    G=GR[g]; nu=np.diag(G)/2; N=len(part)
    typ=[t for c in part for t in c]; cl=[i for i,c in enumerate(part) for t in c]; k=len(typ)
    C=G[np.ix_(typ,typ)]; w=np.array([nu[t]*mass[t] for t in typ]); W=np.array([sum(nu[t]*mass[t] for t in c) for c in part])
    dirs=[(p[i]-p[j])/np.linalg.norm(p[i]-p[j]) for i in range(N) for j in range(i)]
    cand=np.random.default_rng(1).normal(size=(300,3)); cand/=np.linalg.norm(cand,axis=1)[:,None]
    zst=cand[np.argmin(np.abs(cand@np.array(dirs).T).max(axis=1))]
    n=3*k+k; nP=3*N
    # coordinates: p_1..p_N (all, centre included), q_a for all but the last of each cluster, chi
    cols=nP; Dp=np.zeros((N,3,n)); 
    for i in range(N): Dp[i,:,3*i:3*i+3]=np.eye(3)
    Dq=np.zeros((k,3,n)); a0=0
    for i,c in enumerate(part):
        m=len(c)
        for v in range(m-1): Dq[a0+v,:,cols:cols+3]=np.eye(3); cols+=3
        if m>1: Dq[a0+m-1]=-sum(w[a0+v]*Dq[a0+v] for v in range(m-1))/w[a0+m-1]
        a0+=m
    Vth=np.zeros((k,n)); 
    for a in range(k): Vth[a,cols+a]=nu[typ[a]]
    Q=np.concatenate(q); x=np.array([p[cl[a]]+Q[a] for a in range(k)]); Dx=np.array([Dp[cl[a]]+Dq[a] for a in range(k)])
    full,e0=metric(C,w,x,Dx,Vth,np.zeros((k,n)),cl,Q)
    prod=2*np.pi*sum(W[i]*Dp[i].T@Dp[i] for i in range(N)); a0=0; e1=9
    for i,c in enumerate(part):
        I=range(a0,a0+len(c)); ext=np.zeros((len(c),n))
        for u,a in enumerate(I):
            for j in range(N):
                if j!=i: ext[u]+=0.5*sum(C[a,b] for b in range(k) if cl[b]==j)*(A(p[i]-p[j])@(Dp[i]-Dp[j]))
        P,e=metric(C[np.ix_(I,I)],w[list(I)],Q[list(I)],Dq[list(I)],Vth[list(I)],ext); prod+=P; e1=min(e1,e); a0+=len(c)
    if min(e0,e1)<0.3: return None
    d=1/np.sqrt(np.diag(prod)); prod=prod*d[:,None]*d; full=full*d[:,None]*d
    L=np.linalg.cholesky(prod); X=np.linalg.solve(L,np.linalg.solve(L,full).T)
    ev=np.linalg.eigvalsh((X+X.T)/2); s=np.sqrt(sum(W[i]*p[i]@p[i] for i in range(N))); return s*np.abs(ev-1).max()
def unit(): v=rng.normal(size=3); return v/np.linalg.norm(v)
def rand_p(W,s):
    while True:
        p=rng.normal(size=(len(W),3)); p-=np.average(p,axis=0,weights=W); p*=s/np.sqrt(sum(m*v@v for m,v in zip(W,p)))
        if min(np.linalg.norm(p[i]-p[j]) for i in range(len(p)) for j in range(i))>0.5*s: return p
def inner(w,sizes):                # random inner configuration: successive distances given
    m=len(w)
    if m==1: return np.zeros((1,3))
    q=[np.zeros(3)]
    for d in sizes: q.append(q[-1]+unit()*d)
    q=np.array(q); return q-np.average(q,axis=0,weights=w)
if __name__=='__main__':
    cases=[('A2',(1.,1.),[[0],[1]]),('B2',(1.,1.),[[0],[1]]),('G2',(1.,1.),[[0],[1]]),
           ('A2',(1.,.6),[[0,1],[0]]),('A2',(1.,.6),[[0,1],[0,1]]),('B2',(.7,1.),[[0,1],[1]]),('B2',(.7,1.),[[0,1],[0]]),('G2',(1.,.8),[[0,1],[1]]),
           ('A3',(1.,.7,1.2),[[0,1,2],[1]]),('C3',(1.,.7,1.2),[[0,1,2],[2]]),('C3',(1.,.7,1.2),[[0,1],[2],[1]])]
    for g,mass,part in cases:
        nu=np.diag(GR[g])/2; W=[sum(nu[t]*mass[t] for t in c) for c in part]; print(g,'masses',mass,'clusters (types)',part)
        for s in (1e2,1e3,1e4,1e5):
            out=[]
            for d in ([0] if max(map(len,part))==1 else [1e-4,1e-2,1.,10.,1e-2*s,0.05*s]):
                if d>0.051*s or (d==10. and s<1e3): continue
                worst=0
                for _ in range(25):
                    q=[inner(np.array([nu[t]*mass[t] for t in c]),[d*(10**rng.uniform(-1.5,0) if v else 1) for v in range(len(c)-1)]) for c in part]
                    r=test(g,mass,part,rand_p(W,s),q); worst=max(worst,r if r is not None else np.nan)
                out.append('%s:%.3f'%('-' if d==0 else '%.0e'%d,worst))
            print('   s=%.0e  inner distance: s*max|ev-1|  '%s,'  '.join(out),flush=True)
