# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of
# magnetic monopoles on R^3 (generalised Sen conjecture). Nothing here concerns cryptography, code-breaking or security.
# REFEREE TEST (a'), stronger than counting: Theorem 5.3 says that the whole low spectrum of A_s^2 converges to that of the
# free particles: flat R^3 (relative position) (x) Lambda(eh_1-eh_2), weight shifted by the degree of the phase form, and for two IDENTICAL
# particles only the part invariant under x -> -x, eh_1-eh_2 -> -(eh_1-eh_2) (this is the statistics sign of Lemma 6.5).
# Left: Taub-NUT / Atiyah-Hitchin at s = 100, 1000, 4000.  Right: the flat model.  The isolated L2 form is listed as eigenvalue 0 of degree 2.
import numpy as np, scipy.linalg as sl, importlib.util, os
sp_=importlib.util.spec_from_file_location("coh1",os.path.join(os.path.dirname(os.path.abspath(__file__)),"coh1_smalleig.py"))
C=importlib.util.module_from_spec(sp_); sp_.loader.exec_module(C)
import scipy.sparse as sp, scipy.sparse.linalg as sla
def flat(j,b,parity,s=1000.,n=500,Rmax=40.,nev=4):
    # forms on R^3 with weight tau^(b+q): same finite elements, components without s3; parity = +1,-1 under the antipodal map, 0 = all
    D,I,L,deg=C.algebra(j); Id=np.eye(len(deg)); cond=[I[2],L[2]]
    if parity: cond.append(sl.expm(np.pi*L[0])-parity*Id)
    B,dg=C.subspace(np.vstack(cond),deg); m=B.shape[1]
    if m==0: return {q:[] for q in range(4)}
    DB=B.conj().T@D@B; assert np.abs(D@B-B@DB).max()<1e-9
    r=np.exp(np.linspace(np.log(0.01),np.log(Rmax*s),n+1)); rm=np.sqrt(r[1:]*r[:-1]); dr=np.diff(r)
    node=np.zeros(n+1); node[:-1]+=dr/2; node[1:]+=dr/2
    wn=np.array([np.sqrt(r**2*node)*r**(-d)*C.tau(r/s)**(b+d) for d in dg]).T
    wm=np.array([np.sqrt(rm**2*dr)*rm**(-d)*C.tau(rm/s)**(b+d+1) for d in dg]).T
    # B is orthonormal for |s1|=|s2|=1, so the norms are diagonal in it
    k0=[k for k in range(m) if j==0 and dg[k]==0]        # at the origin: constants only
    pos={}; c=0
    for k in k0: pos[(0,k)]=c; c+=1
    for i in range(1,n):
        for k in range(m): pos[(i,k)]=c; c+=1
    nn=c; M=sp.lil_matrix((nn+n*m,nn+n*m),dtype=complex)
    dv=[0]*(nn+n*m)
    for (i,k),p in pos.items():
        dv[p]=dg[k]
        for k2 in range(m):
            if abs(DB[k2,k])>1e-12 and (i,k2) in pos: M[pos[(i,k2)],p]=s*DB[k2,k]*wn[i,k2]/wn[i,k]
        for iv,sg in ((i,-1),(i-1,1)):
            if 0<=iv<n: M[nn+iv*m+k,p]=s*sg/dr[iv]*wm[iv,k]/wn[i,k]
    for i in range(n):
        for k in range(m):
            dv[nn+i*m+k]=dg[k]+1
            for k2 in range(m):
                if abs(DB[k2,k])>1e-12: M[nn+i*m+k2,nn+i*m+k]=-s*DB[k2,k]*wm[i,k2]/wm[i,k]
    M=M.tocsc(); dv=np.array(dv); out={}
    for q in range(4):
        ii=np.where(dv==q)[0]
        if len(ii)<6: out[q]=[]; continue
        A=M[:,ii]; Aq=M.conj().T.tocsc()[:,ii]; Lq=(A.conj().T@A+Aq.conj().T@Aq).tocsc()
        out[q]=list(np.sort(sla.eigsh(Lq,k=nev,sigma=-0.02,return_eigenvectors=False).real))
    return out
def model(j,b,identical):
    if identical: F0=flat(j,b,+1); F1=flat(j,b+1,-1)
    else: F0=flat(j,b,0); F1=flat(j,b+1,0)
    return {q:sorted(list(F0.get(q,[]))+list(F1.get(q-1,[])))[:3] for q in range(5)}
b=1.
for space,sector,name in (("TN",None,"Taub-NUT (two different particles)"),("AH",0,"Atiyah-Hitchin lambda=0 (two identical particles)")):
    print("\n"+name)
    for j in (0,1,2):
        mod=model(j,b,space=="AH")
        if space=="TN" and j==0: mod[2]=[0.]+mod[2][:2]
        for q in range(5):
            line=[]
            for s in (100.,1000.,4000.):
                ev=C.solve(space,j,s,b,sector=sector,n=500)[q]
                line.append(" ".join(f"{x:8.4f}" for x in ev[:3]) if np.isfinite(ev[0]) else "none")
            print(f" j={j} deg {q}:  s=100: {line[0]:28s} s=1000: {line[1]:28s} s=4000: {line[2]:28s} | flat model: "+(" ".join(f"{x:8.4f}" for x in mod[q]) if mod[q] else "none"))
