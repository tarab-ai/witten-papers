# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of
# magnetic monopoles on R^3 (generalised Sen conjecture). Nothing here concerns cryptography, code-breaking or security.
# REFEREE TEST (a), written without the author's program.  Number of small eigenvalues of A_s^2 (Prop. 6.3 of result.md)
# on Taub-NUT and on the Atiyah-Hitchin space, in every degree, with the weight tau of the text (tau = 1 near 0),
# and NOT only for forms invariant under the whole isometry group: all angular momenta j = 0,1,2 are separate runs.
# Metric f^2dr^2+a^2 s1^2+b^2 s2^2+c^2 s3^2, d s1 = s2 s3 cyclic.  Forms = V_j (x) Lambda(s1,s2,s3) (x) {1,dr}, left invariant fields
# X_i act on V_j by i J_i.  Radial finite elements with d o d = 0 exactly: components without dr on nodes, with dr on intervals.
# First node: only forms pulled back from the core (point for Taub-NUT, S^2 for the double cover of Atiyah-Hitchin).
# Last node: Dirichlet (compact supports).
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, scipy.linalg as sl, sys
from scipy.integrate import solve_ivp
from itertools import combinations
idx=[c for q in range(4) for c in combinations(range(3),q)]; pos={c:i for i,c in enumerate(idx)}
def wedge(i,c):
    if i in c: return None,0
    n=sum(1 for x in c if x<i); return tuple(sorted(c+(i,))),(-1)**n
def E(i):
    M=np.zeros((8,8))
    for c in idx:
        t,sg=wedge(i,c)
        if sg: M[pos[t],pos[c]]=sg
    return M
def J(j):
    m=np.arange(j,-j-1,-1); n=len(m)
    Jp=np.zeros((n,n),complex)
    for k in range(n-1): Jp[k,k+1]=np.sqrt(j*(j+1)-m[k+1]*(m[k+1]+1))
    Jm=Jp.conj().T
    return [(Jp+Jm)/2,(Jp-Jm)/2j,np.diag(m).astype(complex)]
Es=[E(i) for i in range(3)]; Is=[e.T for e in Es]
# d on left invariant forms: d s_i = s_j s_k ;  d = sum_i (d s_i)^ i_i on Lambda
dL=sum(Es[(i+1)%3]@Es[(i+2)%3]@Is[i] for i in range(3))
def algebra(j):
    n=int(2*j+1); X=[1j*A for A in J(j)]
    D=np.kron(np.eye(n),dL)+sum(np.kron(X[i],Es[i]) for i in range(3))
    I=[np.kron(np.eye(n),Is[i]) for i in range(3)]
    L=[D@I[i]+I[i]@D for i in range(3)]
    assert np.abs(D@D).max()<1e-12
    deg=np.kron(np.ones(n),np.array([len(c) for c in idx])).astype(int)
    return D,I,L,deg
def null(M,tol=1e-9):
    u,s,v=np.linalg.svd(M); r=(s>tol).sum(); return v[r:].conj().T
def tau(t):
    u=np.clip(t-1,0,1); H=u**3-u**4/2+15*(u**3/3-u**4/2+u**5/5)
    return np.where(t<=1,1.0,np.where(t>=2,np.maximum(t,1.0),1+H))
def subspace(cond,deg):
    # basis of the solution space of cond v=0, homogeneous in degree, each basis vector supported on few monomials
    B=[];dg=[]
    for q in range(4):
        i=np.where(deg==q)[0]
        N=null(cond[:,i]) if len(i) else np.zeros((0,0))
        for k in range(N.shape[1]):
            v=np.zeros(len(deg),complex); v[i]=N[:,k]; B.append(v); dg.append(q)
    return np.array(B).T.reshape(len(deg),-1),np.array(dg,int)
def solve(space,j,s,b,n=500,Rmax=40.,sector=None,nev=4):
    D,I,L,deg=algebra(j); N=len(deg); Id=np.eye(N)
    if space=="TN":
        r=np.exp(np.linspace(np.log(0.01),np.log(Rmax*s),n+1)); rm=np.sqrt(r[1:]*r[:-1])
        met=lambda r:(np.sqrt(1+1/r),r*np.sqrt(1+1/r),r*np.sqrt(1+1/r),1/np.sqrt(1+1/r))
        B,dg=subspace(L[2],deg)                     # invariant under the relative phase
        core=np.vstack([L[0],L[1],L[2],I[0],I[1],I[2]])
        z=r;zm=rm
    else:
        r,met=AH(n,Rmax*s); rm=np.concatenate([[.5*(r[0]+r[1])],np.sqrt((r[2:]-np.pi)*(r[1:-1]-np.pi))+np.pi])
        R1=sl.expm(np.pi*L[0]); R3=sl.expm(np.pi*L[2]); sg=1 if sector==0 else -1
        B,dg=subspace(np.vstack([R1-Id,R3-sg*Id]),deg)
        core=np.vstack([I[0],L[0]])
        z=r;zm=rm
    m=B.shape[1]
    if m==0: return {q:np.array([np.inf]) for q in range(5)}
    DB=B.conj().T@D@B; assert np.abs(D@B-B@DB).max()<1e-9
    Bc,dc=subspace(np.vstack([core,Id-B@B.conj().T]),deg); Kc=B.conj().T@Bc     # allowed values at the first node
    dr=np.diff(r); node=np.zeros(n+1); node[:-1]+=dr/2; node[1:]+=dr/2
    monos=[idx[i%8] for i in range(N)]
    def gram(rr,q_extra):
        f,a,bb,c=met(rr); e=[a,bb,c]; vol=f*a*bb*np.abs(c); w=tau(zf(rr)/s)
        G=np.zeros((len(rr),m,m),complex)
        dens=np.array([vol*(1 if not q_extra else 1/f**2)*w**(2*(b+len(mm)+q_extra))/np.prod([e[i]**2 for i in mm],axis=0) if mm else vol*(1 if not q_extra else 1/f**2)*w**(2*(b+q_extra)) for mm in monos])
        return np.einsum('ia,ir,ib->rab',B.conj(),dens,B)
    zf=lambda x:x
    Gn=gram(r,0)*node[:,None,None]; Gm=gram(rm,1)*dr[:,None,None]
    # Cholesky per point: norm^2 = |C u|^2
    Cn=np.array([np.linalg.cholesky(g).conj().T for g in Gn]); Cm=np.array([np.linalg.cholesky(g).conj().T for g in Gm])
    Cni=np.array([np.linalg.inv(c) for c in Cn]); Cmi=np.array([np.linalg.inv(c) for c in Cm])
    # unknown at node 0: Kc y, orthonormalised
    g0=Kc.conj().T@Gn[0]@Kc if Kc.shape[1] else np.zeros((0,0)); 
    if Kc.shape[1]: P0=Kc@np.linalg.inv(np.linalg.cholesky(g0).conj().T)
    # blocks: node variables: node0 (dim kc), nodes 1..n-1 (m each); interval variables 0..n-1 (m each)
    kc=Kc.shape[1]; nn=kc+(n-1)*m; ni=n*m
    def nodemap(k):  # physical value at node k as matrix from unknown; offset
        if k==0: return (P0 if kc else np.zeros((m,0))),0
        return Cni[k],kc+(k-1)*m
    rows=[];cols=[];vals=[]
    def add(M,ro,co):
        i,jx=np.nonzero(np.abs(M)>0); rows.extend(ro+i);cols.extend(co+jx);vals.extend(M[i,jx])
    for k in range(n):             # node k -> node k (angular), columns node vars
        P,o=nodemap(k)
        if P.shape[1]:
            if k==0:
                y=DB@Kc; X=np.linalg.lstsq(Kc,y,rcond=None)[0] if kc else y
                assert np.abs(Kc@X-y).max()<1e-8
                c0=np.linalg.cholesky(g0).conj().T; add(s*c0@X@np.linalg.inv(c0),0,0)
            else: add(s*Cn[k]@DB@P,o,o)
        for iv,sgn in ((k,-1.),(k-1,1.)):  # radial derivative into interval iv
            if 0<=iv<n and P.shape[1]: add(s*sgn/dr[iv]*Cm[iv]@P,nn+iv*m,o)
        add(-s*Cm[k]@DB@Cmi[k],nn+k*m,nn+k*m)
    M=sp.csc_matrix((vals,(rows,cols)),shape=(nn+ni,nn+ni))
    degv=np.concatenate([dc,np.tile(dg,n-1),np.tile(dg+1,n)]).astype(int)
    out={}
    assert abs(M@M).max()<1e-6*max(1,abs(M).max()**2)
    for q in range(5):
        i=np.where(degv==q)[0]
        if len(i)==0: out[q]=np.array([np.inf]); continue
        A=M[:,i]; Aq=M.conj().T.tocsc()[:,i]
        Lq=(A.conj().T@A+Aq.conj().T@Aq).tocsc()
        k=min(nev,len(i)-2); ev=sla.eigsh(Lq,k=k,sigma=-0.02,which='LM',return_eigenvectors=False)
        out[q]=np.sort(ev.real)
    return out
def AH(n,R):
    # Atiyah-Hitchin: a'=(f/2bc)((b-c)^2-a^2) and cyclic, f=-b/r, r>=pi, a=0 at r=pi (collapsing direction s1), c -> -2
    def rhs(r,y):
        a,b,c=y; f=-b/r
        return [f/(2*b*c)*((b-c)**2-a*a),f/(2*c*a)*((c-a)**2-b*b),f/(2*a*b)*((a-b)**2-c*c)]
    e=1e-3; p=np.pi
    y0=[2*e,p+e/2,-p+e/2]
    grid=np.pi+np.exp(np.linspace(np.log(0.01),np.log(R),n+1))
    Rs=60.
    sol=solve_ivp(rhs,(p+e,Rs),y0,rtol=1e-11,atol=1e-13,dense_output=True,method='LSODA')
    def met(r):
        r=np.asarray(r,float); y=np.zeros((3,len(r))); sm=r<=45
        if sm.any(): y[:,sm]=sol.sol(r[sm])
        # for large r the Taub-NUT form with negative mass, exact up to exponentially small terms
        big=~sm; x=r[big]; V=1-2/x; y[0,big]=x*np.sqrt(V); y[1,big]=x*np.sqrt(V); y[2,big]=-2/np.sqrt(V)
        a,b,c=np.abs(y); return (b/r,a,b,c)
    if not hasattr(AH,'told'):
        AH.told=1; y=sol.sol(40.); V=1-2/40.
        print("AH check at r=40: a,b,c =",y,"  Taub-NUT with mass -1:",40*np.sqrt(V),40*np.sqrt(V),-2/np.sqrt(V))
    return grid,met
if __name__=="__main__":
    for space,sector,js in (("TN",None,(0,.5,1,2)),("AH",0,(0,1,2)),("AH",1,(0,1,2))):
        name={"TN":"Taub-NUT, SU(3) (1,1), lambda=0","AH":"Atiyah-Hitchin (2), lambda=%s"%("0" if sector==0 else "1/2")}[space]
        print("\n"+name)
        for b in (1.,3.):
            for j in js:
                for s in ((10,100,1000) if j==0 else (100,)):
                    ev=solve(space,j,float(s),b,sector=sector,n=500 if j==0 else 250)
                    print(f" b={b:.0f} j={j} s={s:5d}: "+" | ".join(f"deg {q}: "+(" ".join(f"{x:.4f}" for x in ev[q][:3]) if np.isfinite(ev[q][0]) else "none") for q in range(5))); sys.stdout.flush()
