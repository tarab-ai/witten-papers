# Context (true and complete): theoretical particle physics, proton decay in M-theory on G2 manifolds (independent check).
# Ways to suppress p -> pi0 e+ when the 10's of SU(5) sit at points P_a of Q. Leading operator: one term per point,
#   A(l,q) = 2 sum_a conj(Uc_a) U_a D_qa conj(E_la)   (times 2 pi C (alpha L)^(2/3)/M_GUT^2),
# Uc, U, D_q, E_l: unit vectors of the light u^c, u, d_q, e^c_l in the space of the 10's.  Aligned case: |A(e,d)| = 2|Vud|^2.
import numpy as np, itertools
from scipy.optimize import minimize
pi=np.pi; rng=np.random.default_rng(3)
mpr,mpi,mK,mmu,me=.938272,.134977,.497611,.105658,.000511
ps=lambda m,l:np.sqrt((1-((m+l)/mpr)**2)*(1-((m-l)/mpr)**2))*(1-m**2/mpr**2)
w=np.array([[.159**2/2*ps(mpi,me),.0854**2*ps(mK,me)],[.159**2/2*ps(mpi,mmu),.0860**2*ps(mK,mmu)]])   # rows e, mu; columns pi0 (d), K0 (s)
print("weights relative to e+pi0: e+K0 %.3f mu+pi0 %.3f mu+K0 %.3f"%(w[0,1]/w[0,0],w[1,0]/w[0,0],w[1,1]/w[0,0]))
def U3(p):
    a,b,c,d=p[:4]; ca,sa,cb,sb,cc,sc=np.cos(a),np.sin(a),np.cos(b),np.sin(b),np.cos(c),np.sin(c); e=np.exp(1j*d)
    M=np.array([[cb*cc,cb*sc,sb/e],[-ca*sc-sa*sb*cc*e,ca*cc-sa*sb*sc*e,sa*cb],[sa*sc-ca*sb*cc*e,-sa*cc-ca*sb*sc*e,ca*cb]])
    return np.diag(np.exp(1j*np.asarray(p[4:7])))@M@np.diag(np.exp(1j*np.array([0,p[7],p[8]])))
CKM=U3([.0418,.00382,.2263,1.2,0,0,0,0,0]); Vud=abs(CKM[0,0])
def amp(Uc,Up,Dn,E): return 2*np.einsum('a,a,aq,al->lq',Uc.conj(),Up,Dn[:,:2],E[:,:2].conj())    # columns = mass eigenstates
def tot(A): return np.sum(w*abs(A)**2)
ref=w[0,0]*(2*Vud**2)**2
print("== A. M_u symmetric and M_e = M_d^T at the unification scale: |A(e,d)| = 2 sum_a |U_a|^2|D_a|^2 >= 2|Vud|^2/N (Cauchy-Schwarz), N points")
def f(p,mode): 
    U=U3(p); D=U@CKM; A=amp(U[:,0],U[:,0],D,D); return (abs(A[0,0])/(2*Vud**2))**2 if mode==0 else tot(A)/ref
for mode,lab in ((0,'e+pi0 rate / aligned rate'),(1,'sum of e+pi0, mu+pi0, e+K0, mu+K0 / aligned e+pi0')):
    b=min((minimize(f,rng.uniform(-3,3,9),args=(mode,),method='Nelder-Mead',options=dict(maxiter=6000,fatol=1e-12,xatol=1e-9)).fun for _ in range(40)))
    print("   N=3, numerical minimum of %s: %.5f  (bound 1/N^2 = %.5f)"%(lab,b,1/9))
print("   N=3, aligned: four modes / e+pi0 = %.3f"%(tot(amp(np.eye(3)[0],np.eye(3)[0],CKM,CKM))/ref))
print("== B. lepton mixing free, |Uc_a| = |U_a|, third family at its own point: sum_{l,q}|A|^2 = 4 sum_a |U_a|^4 >= 2 (aligned: 4)")
def g(p):
    c,s=np.cos(p[0]),np.sin(p[0]); U=np.array([[c,-s*np.exp(1j*p[1])],[s*np.exp(-1j*p[1]),c]]); th=.2269
    D=U@np.diag([1,np.exp(1j*p[5])])@np.array([[np.cos(th),np.sin(th)],[-np.sin(th),np.cos(th)]])
    c,s=np.cos(p[2]),np.sin(p[2]); E=np.diag([1,np.exp(1j*p[3])])@np.array([[c,-s],[s,c]])
    A=2*np.einsum('a,aq,al->lq',abs(U[:,0])**2,D,E.conj()); return tot(A)/ref,np.sum(abs(A)**2),abs(A[0,0])**2/(2*Vud**2)**2
r=[minimize(lambda p:g(p)[0],rng.uniform(-3,3,6),method='Nelder-Mead',options=dict(maxiter=5000,fatol=1e-12,xatol=1e-9)) for _ in range(40)]; k=min(r,key=lambda x:x.fun); q=g(k.x)
print("   numerical minimum of the four visible modes / aligned e+pi0: %.4f (sum |A|^2 = %.3f); aligned sum / aligned e+pi0 = %.4f"%(q[0],q[1],g(np.zeros(6))[0]))
k2=min((minimize(lambda p:g(p)[2],rng.uniform(-3,3,6),method='Nelder-Mead',options=dict(maxiter=5000,fatol=1e-14,xatol=1e-10)) for _ in range(20)),key=lambda x:x.fun); print("   e+pi0 alone: minimum %.1e"%k2.fun)
lim=np.array([[2.4e34,1.0e33],[1.6e34,3.6e33]])      # present limits e+pi0, e+K0, mu+pi0, mu+K0 (2010.16098, PDG 2024, 2208.13188)
def worst(A): return np.max(w*abs(A)**2*lim)/(ref*2.4e34)
def Bamp(p): 
    c,s=np.cos(p[0]),np.sin(p[0]); U=np.array([[c,-s*np.exp(1j*p[1])],[s*np.exp(-1j*p[1]),c]]); th=.2269
    D=U@np.diag([1,np.exp(1j*p[5])])@np.array([[np.cos(th),np.sin(th)],[-np.sin(th),np.cos(th)]])
    c,s=np.cos(p[2]),np.sin(p[2]); E=np.diag([1,np.exp(1j*p[3])])@np.array([[c,-s],[s,c]]); return 2*np.einsum('a,aq,al->lq',abs(U[:,0])**2,D,E.conj())
nm=lambda h,k,n: min(minimize(h,rng.uniform(-3,3,k),method='Nelder-Mead',options=dict(maxiter=8000,fatol=1e-12,xatol=1e-9)).fun for _ in range(n))
def Aamp(p): U=U3(p); D=U@CKM; return amp(U[:,0],U[:,0],D,D)
a_,b_=nm(lambda p:worst(Aamp(p)),9,60),nm(lambda p:worst(Bamp(p)),6,60)
print("   strongest of the four present limits, rate relative to aligned e+pi0: class A >= %.4f (bound on C weaker by at most %.2f), class B >= %.4f (%.2f)"%(a_,a_**-.5,b_,b_**-.5))
print("== C. exact zeros of all kinematically allowed modes, three 10's, no heavy fields")
I3=np.eye(3,dtype=complex)
A=amp(I3[0],I3[0],CKM,I3[:,[1,2,0]]); print("   C1: tau^c in the 10 of u^c and (u,d'): sum |A|^2 = %.1e ; loss: m_tau > m_p"%np.sum(abs(A)**2))
U=CKM.conj().T; cur=[abs(U[2,0]),abs(I3[2,0]),abs(I3[2,1])]           # points = down-quark basis; u_a = conj(V_ua), d_a, s_a at the point a=3 of u^c
print("   C2: u^c in the 10 of b: overlaps of the current u^c -> u, d, s: %.4f (=|Vub|), %.0e, %.0e ; every gauge boson amplitude carries one of them"%tuple(cur))
print("== D. one membrane instanton per coupling: |M_ab| = |M_ba| for M_u and |M_e^T| = |M_d| entry by entry, all Wilson line phases free")
iu=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
def mats(p):
    S=np.zeros((3,3)); 
    for k,(i,j) in enumerate(iu): S[i,j]=S[j,i]=np.exp(-abs(p[k]))
    Mu=S*np.exp(1j*p[6:15].reshape(3,3)); T=np.exp(-abs(p[15:24].reshape(3,3))); return Mu,T*np.exp(1j*p[24:33].reshape(3,3)),T*np.exp(1j*p[33:42].reshape(3,3))
def lightfirst(M): L,s,R=np.linalg.svd(M); return L[:,::-1].conj(),s[::-1],R[::-1].conj().T     # x^T M y diagonal: x = conj(L), y = R^dagger
tgt=dict(u=(np.log(1/300),np.log(1/300)),d=(np.log(1/20),np.log(1/55)),e=(np.log(1/207),np.log(1/17)))
def obj(p,mu,full=False):
    Mu,Md,Me=mats(p); Ucc,su,Uu=lightfirst(Mu); Dd,sd,_=lightfirst(Md); Ee,se,_=lightfirst(Me)   # Mu: u^c_a M_ab Q_b ; Md: Q_a M_ab d^c_b ; Me: e^c_a M_ab L_b
    A=amp(Ucc[:,0],Uu[:,0],Dd,Ee); V=abs(Uu.conj().T@Dd); t=tot(A)/ref
    pen=0
    for s,(x,y) in ((su,tgt['u']),(sd,tgt['d']),(se,tgt['e'])): pen+=(np.log(s[0]/s[1])-x)**2+(np.log(s[1]/s[2])-y)**2
    pen+=sum(np.log(V[i,j]/abs(CKM[i,j]))**2*4 for i,j in ((0,1),(1,2),(0,2)))+4*(V[0,0]-Vud)**2
    if full: return t,pen,A,V,(su,sd,se),Ucc,Uu,Dd,Ee
    return np.log(t+1e-9)+mu*pen
best=None
for trial in range(24):
    p=np.concatenate([rng.uniform(0,9,6),rng.uniform(-3,3,9),rng.uniform(0,7,9),rng.uniform(-3,3,18)])
    for mu in (.3,3,30,300): p=minimize(obj,p,args=(mu,),method='L-BFGS-B',options=dict(maxiter=400,maxfun=40000)).x
    r=obj(p,1,True)
    if r[1]<.02 and (best is None or r[0]<best[0]): best=r+(p,)
if best is None: print("   no point found")
else:
    print("   smallest visible total / aligned e+pi0 found: %.2e (penalty %.1e: mass ratios and |V| reproduced)"%(best[0],best[1]))
    print("   |V| row 1:",np.round(best[3][0],4)," mass ratios u %.1e %.1e d %.1e %.1e e %.1e %.1e"%tuple(x for s in best[4] for x in (s[0]/s[1],s[1]/s[2])))
    print("   |Uc|,|U|,|D_d|,|E_e|,|E_mu| at the three points:"); [print("     ",np.round(abs(v),4)) for v in (best[5][:,0],best[6][:,0],best[7][:,0],best[8][:,0],best[8][:,1])]
print("== E. heavy pairs 10 + 10bar on the two fixed circles of 244: light u^c and light (u,d) from different 10's by a selection rule")
def search(n,r,k,lim=1):
    sh=dict(uc=4*r,Q=-r,ec=-6*r); out=[]; rg=np.random.default_rng(0)
    for loc in itertools.product((0,1),repeat=2*k+1):
        if list(loc[:k+1])!=sorted(loc[:k+1]) or list(loc[k+1:])!=sorted(loc[k+1:]): continue
        for ch in itertools.product(range(n),repeat=2*k):       # charge of the first 10 set to 0 (overall shift of 10 against 10bar)
            s=(0,)+ch[:k]; t=ch[k:]; sup={}; ok=True
            for c,x in sh.items():
                M=np.array([[1. if (s[i]+x*loc[i]+t[j]-x*loc[k+1+j])%n==0 else 0. for j in range(k)] for i in range(k+1)])*rg.uniform(1,2,(k+1,k))
                u,sv,_=np.linalg.svd(M)
                if sv[-1]<1e-9: ok=False; break
                v=u[:,-1]; sup[c]=frozenset(np.nonzero(abs(v)>1e-9)[0])
            if ok and not (sup['uc']&sup['Q']): out.append((loc,s,t,{c:sorted(x) for c,x in sup.items()}))
            if len(out)>=lim: return out
    return out
for n,r in ((4,1),(6,1),(6,2),(8,2),(12,4)):
    for k in (1,2):
        o=search(n,r,k)
        print("   n=%d r=%d, %d pair(s):"%(n,r,k),"none" if not o else "circles of 10s %s, 10bars %s; charges %s, %s; light fields in the 10s number %s"%(o[0][0][:k+1],o[0][0][k+1:],o[0][1],o[0][2],o[0][3]))
print("   construction: m = order of 5r mod n; 10's on S2 with charges j*5r, j = 0..m-1, 10bar's on S1 with charges -j*5r, j = 1..m-1 (m-1 heavy pairs)")
for n,r in ((4,1),(6,1),(6,2),(8,1),(8,3),(12,1),(12,4),(14,3)):
    g=5*r%n; m=next(j for j in range(1,n+1) if j*g%n==0); sh=dict(uc=5*r,Q=0,ec=-5*r); light={}     # common shift -r of the 10 absorbed
    for c,x in sh.items():
        M=np.array([[float((i*g+x-j*g)%n==0) for j in range(1,m)] for i in range(m)]); uu,sv,_=np.linalg.svd(M); v=uu[:,-1]
        assert sv[-1]>.5; light[c]=[i for i in range(m) if abs(v[i])>1e-9]
    print("   n=%2d r=%d: Q_w = %d/%d mod 1, %d heavy pairs, light u^c, Q, e^c from the 10's number"%(n,r,g,n,m-1),light,"; all different:",len({tuple(v) for v in light.values()})==3)
print("== F. regular part of F at P = P': lower bound -cot(r_inj/R)/(4 pi R) from the Dirichlet problem on the embedded ball, round S^3/Z_n")
for n,r,L in ((2,1,8),(4,1,8),(6,1,6),(8,1,27.31),(12,1,44.78)):
    R=(n*L/(2*pi**2))**(1/3); al=1/26; M11=2*pi/(al*L)**(1/3); print("   n=%2d L=%5.2f: R M_GUT = %.2f, M11/M_GUT = %.1f, |F| lowered by at most %.0f%%/C"%(n,L,R,M11,100/np.tan(pi/n)/R/M11))
print("== G. SU(5) and SO(10) gauge bosons, symmetric M_u: smallest Gamma(nu pi+)/Gamma(e+ pi0 + mu+ pi0) with eqs. (3a)-(3c) of hep-ph/0410198, k2 <= k1")
def ratio(p):
    V2,V3,V4=U3(p[:9]),U3(p[9:18]),U3(p[18:27]); k=np.sin(p[28])**2; a=np.exp(1j*p[27])*CKM[0]; RG=1.05
    cl=np.exp(1j*p[27])*V2[:,0]+a[0]*(V2@CKM.conj().T)[:,0]; m=a@V4.conj().T@V3
    cr=np.exp(1j*p[27])*V3[0]+k*(V4@CKM.conj().T)[0,0]*m; cn=a[0]*V3[0]+k*V4[0,0]*m
    return 2*np.sum(abs(cn)**2)/(RG**2*np.sum(abs(cl[:2])**2)+np.sum(abs(cr[:2])**2))
v=sorted(minimize(ratio,rng.uniform(-3,3,29),method='L-BFGS-B',options=dict(maxiter=3000,maxfun=200000)).fun for _ in range(60)); print("   smallest values found:",np.round(v[:3],4))
