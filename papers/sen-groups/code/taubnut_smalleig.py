# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of
# magnetic monopoles on R^3 (generalised Sen conjecture). Nothing here concerns cryptography, code-breaking or security.
# Numerical test of the count of small eigenvalues (section 6 of result.md) for m=(1,1), SU(3): Taub-NUT, V=1+1/r.
# Forms invariant under the isometry group: f | g1 dr, g s3 | h dr s3, k s1s2 | p dr s1s2, q s1s2s3 | u dr s1s2s3, d s3 = s1 s2.
# Norm in degree q: ||w_q u||, w_q=((s+r)/s)^(b+q); differential s*d.
# Predicted number of eigenvalues -> 0 of the weighted Laplacian at scale s: degrees 0,1: 0; degree 2: 1 (the L2 form);
# degree 3: 1 and degree 4: 1 (H_c^3(R^3) times Lambda of the relative phase).  All other eigenvalues stay >= const.
# True cohomology (= compact supports of C^2): degree 4 only; so the small eigenvalues in degrees 2 and 3 are one pair.
import numpy as np, scipy.linalg as sl
def run(s,b,n=900,rmin=1e-3,Rmax=60.):
    x=np.linspace(np.log(rmin),np.log(Rmax*s),n+1); r=np.exp(x); rm=np.sqrt(r[1:]*r[:-1]); dr=np.diff(r)
    V=lambda r:1+1/r
    W=lambda r,q:((s+r)/s)**(2*(b+q))
    node=np.zeros(n+1); node[:-1]+=dr/2; node[1:]+=dr/2
    vol=lambda r:V(r)*r*r
    # nodes: f,g,k,q ; midpoints: g1,h,p,u (they carry dr)
    N={'f':W(r,0)*vol(r)*node,'g':W(r,1)*vol(r)*V(r)*node,'k':W(r,2)*vol(r)/(V(r)*r*r)**2*node,'q':W(r,3)*vol(r)*V(r)/(V(r)*r*r)**2*node,
       'g1':W(rm,1)*vol(rm)/V(rm)*dr,'h':W(rm,2)*vol(rm)*dr,'p':W(rm,3)*vol(rm)/V(rm)/(V(rm)*rm*rm)**2*dr,'u':W(rm,4)*vol(rm)/(V(rm)*rm*rm)**2*dr}
    Dm=np.zeros((n,n+1)); i=np.arange(n); Dm[i,i]=-1/dr; Dm[i,i+1]=1/dr
    A=np.zeros((n,n+1)); A[i,i]=.5; A[i,i+1]=.5; I=np.eye(n+1); Im=np.eye(n)
    S=lambda M,a,c:s*np.sqrt(N[a])[:,None]*M/np.sqrt(N[c])[None,:]
    # outer end r=Rmax*s: Dirichlet for the node functions; smoothness at r=0: g=q=k=0 at the first node
    # (s3, s1s2, s1s2s3 are not smooth at the origin unless the coefficients vanish there)
    F=slice(0,n); G=slice(1,n)
    d0=S(Dm,'g1','f')[:,F]
    d1=np.block([[np.zeros((n,n)),S(Dm,'h','g')[:,G]],[np.zeros((n-1,n)),S(I,'k','g')[G,G]]])
    d2=np.hstack([-S(Im,'p','h'),S(Dm,'p','k')[:,G]])
    d2_check=np.abs(d2@d1).max()/max(np.abs(d2).max()*np.abs(d1).max(),1)
    d3=S(Dm,'u','q')[:,G]
    ev={}
    ev[0]=np.linalg.eigvalsh(d0.T@d0)
    z=np.zeros
    L1=np.block([[d0@d0.T,z((n,n-1))],[z((n-1,n)),z((n-1,n-1))]])+d1.T@d1
    ev[1]=np.linalg.eigvalsh(L1)
    ev[2]=np.linalg.eigvalsh(d1@d1.T+d2.T@d2)
    ev[3]=np.sort(np.concatenate([np.linalg.eigvalsh(d2@d2.T),np.linalg.eigvalsh(d3.T@d3)]))
    ev[4]=np.linalg.eigvalsh(d3@d3.T)
    return ev
if __name__=="__main__":
    for b in (1.0,3.0):
        for s in (10,100,1000,10000):
            ev=run(float(s),b)
            print(f"b={b} s={s}: "+"  ".join(f"deg {q}: {ev[q][0]:.4f} {ev[q][1]:.3f}" for q in range(5)))
