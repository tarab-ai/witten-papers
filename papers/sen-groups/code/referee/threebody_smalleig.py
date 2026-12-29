# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of
# magnetic monopoles on R^3 (generalised Sen conjecture). Nothing here concerns cryptography, code-breaking or security.
# REFEREE TEST (b): three particles a,b,c, where a,b have the Taub-NUT interaction (one bound state, degree 2) and c is free:
# X = Taub-NUT x R^3 (the circle factor of the second relative phase only multiplies everything by Lambda(dtheta) and is left out).
# The weight is NOT a product: w = tau(sqrt(r^2+R^2)/s)^(b+q).  So the pair (a,b) is spread over all scales between 1 and s,
# which is the many-body difficulty in Step 1 of section 5.  Forms invariant under SU(2) x SO(3).
# Prediction of Prop. 6.3: Poincare polynomial of the small eigenvalues x^3 (x^2 + x^3 + x^4): one each in degrees 5, 6, 7:
#   5 = bound pair + c;  6, 7 = three free particles (H_c^6(R^6) and the phase of the pair).   H_c(X) = C in degree 7 only.
# The rest of the spectrum should converge to that of the free states: [pair bound] R^3 with weight b+2, [free] R^3 x R^3 (x) Lambda(phase).
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, sys, importlib.util, os
sp_=importlib.util.spec_from_file_location("coh1",os.path.join(os.path.dirname(os.path.abspath(__file__)),"coh1_smalleig.py"))
C=importlib.util.module_from_spec(sp_); sp_.loader.exec_module(C); tau=C.tau
def radial(n,rmin,rmax,comps,rules,first,dens):
    """comps: list (name,deg) of node components; each has a partner 'd'+name (deg+1) on intervals.
    rules: angular part of d, {name: name2} with coefficient +1.  first: names allowed at the first node."""
    r=np.exp(np.linspace(np.log(rmin),np.log(rmax),n+1)); rm=np.sqrt(r[1:]*r[:-1]); dr=np.diff(r)
    node=np.zeros(n+1); node[:-1]+=dr/2; node[1:]+=dr/2
    var=[];deg=[];pos=[];nrm=[];ix={}
    for nm,q in comps:
        for i in range(n):                       # last node: Dirichlet
            if i==0 and nm not in first: continue
            ix[(nm,i)]=len(var); var.append((nm,i)); deg.append(q); pos.append(r[i]); nrm.append(dens(nm,r[i],0)*node[i])
    for nm,q in comps:
        for i in range(n):
            ix[('d'+nm,i)]=len(var); var.append(('d'+nm,i)); deg.append(q+1); pos.append(rm[i]); nrm.append(dens(nm,rm[i],1)*dr[i])
    M=sp.lil_matrix((len(var),len(var)))
    for (nm,i),p in ix.items():
        if nm[0]!='d':
            M[ix[('d'+nm,i)],p]=-1/dr[i]
            if i>0: M[ix[('d'+nm,i-1)],p]=1/dr[i-1]
            if nm in rules and (rules[nm],i) in ix: M[ix[(rules[nm],i)],p]=1
        elif nm[1:] in rules: M[ix[('d'+rules[nm[1:]],i)],p]=-1
    M=M.tocsr(); assert abs(M@M).max()<1e-9
    return M,np.array(deg),np.array(pos),np.array(nrm)
V=lambda r:1+1/r
def densTN(flat):
    W=(lambda r:1.) if flat else V
    ang={'1':lambda r:1.,'3':lambda r:W(r),'12':lambda r:1/(W(r)*r*r)**2,'123':lambda r:W(r)/(W(r)*r*r)**2}
    return lambda nm,r,q: W(r)*r*r*ang[nm](r)*(1/W(r) if q else 1.)
def TN(n,rmax): return radial(n,0.02,rmax,[('1',0),('3',1),('12',2),('123',3)],{'3':'12'},['1'],densTN(False))
def R3(n,rmax): return radial(n,0.05,rmax,[('1',0),('w',2)],{},['1'],lambda nm,r,q:r*r*(1. if nm=='1' else r**-4))
def R3phase(n,rmax):   # flat R^3 x circle: d of the phase form is 0
    return radial(n,0.05,rmax,[('1',0),('3',1),('12',2),('123',3)],{},['1','3'],densTN(True))
def lowest(facs,s,b,nev=4,tol=0):
    M1,q1,p1,n1=facs[0]
    if len(facs)==2:
        M2,q2,p2,n2=facs[1]
        D=sp.kron(M1,sp.identity(len(q2)))+sp.kron(sp.diags((-1.)**q1),M2)
        q=(q1[:,None]+q2[None,:]).ravel(); R=np.sqrt(p1[:,None]**2+p2[None,:]**2).ravel(); nn=(n1[:,None]*n2[None,:]).ravel()
    else: D,q,R,nn=M1,q1,p1,n1
    W=np.sqrt(nn)*tau(R/s)**(b+q); A=(sp.diags(W)@D@sp.diags(1/W)*s).tocsc(); At=A.T.tocsc(); out={}
    for k in range(q.max()+1):
        i=np.where(q==k)[0]; X=A[:,i]; Y=At[:,i]; L=(X.T@X+Y.T@Y).tocsc()
        try: out[k]=np.sort(sla.eigsh(L,k=nev,sigma=-0.05,return_eigenvectors=False))
        except Exception as e: out[k]=np.array([np.nan])
    return out
if __name__=="__main__":
    b=1.; n=56; Rm=15.
    for s in (10.,100.,1000.):
        ev=lowest([TN(n,Rm*s),R3(n,Rm*s)],s,b)
        print(f"X = Taub-NUT x R^3, b={b:.0f}, s={s:.0f}, unknowns {len(TN(n,Rm*s)[1])*len(R3(n,Rm*s)[1])}")
        for k in ev: print(f"   deg {k}: "+" ".join(f"{x:9.4f}" for x in ev[k])); 
        sys.stdout.flush()
    s=1000.
    fr=lowest([R3phase(n,Rm*s),R3(n,Rm*s)],s,b); bd=lowest([R3(n,Rm*s)],s,b+2)
    print("free states at the same resolution: union of [three free particles] and [bound pair (degree 2) + c]")
    for k in fr:
        u=sorted(list(fr[k])+list(bd.get(k-2,[])))[:4]; print(f"   deg {k}: "+" ".join(f"{x:9.4f}" for x in u))
