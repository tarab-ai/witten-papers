# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of magnetic
# monopoles on R^3 (generalised Sen conjecture). It has nothing to do with cryptography, code-breaking or security.
# REFEREE CHECK (numerical, no error bounds) of Theorem 5.3 for m=(1,1), SU(3): Taub-NUT, V=1+1/r, W=V r^2=r^2+r, in the sector of
# invariant 2-forms h dr^s3 + k s1^s2 (ds3=s1^s2).  With a=k, b=hW, p=a+b, q=a-b:
#   |u|^2 = 1/2 int (p^2+q^2)/W dr,   |du|^2+|d*u|^2 = 1/2 int [ (p'-p/W)^2 + (q'+q/W)^2 ] r^2/W^2 dr.
# p=r/(1+r) is the L2 harmonic form.  We compute the lowest eigenvalues mu of |du|^2+|d*u|^2 = mu |u/rho|^2, rho=1+r, for forms
# with support in r<R.  Hardy (5.3 b): the lowest one ->0 for R->oo (the bound state), the next stays >= c>0 (the continuous spectrum begins at (3/2)^2=2.25).
# Also: orthogonality to chi*alpha (chi of compact support) in place of the first eigenvector, as in the theorem; and the tails (5.9).
import numpy as np, scipy.linalg as sl
def sector(sign,R,n=1500,r0=1e-4):
    x=np.linspace(np.log(r0),np.log(R),n+1); r=np.exp(x); rm=np.sqrt(r[1:]*r[:-1]); dr=np.diff(r); W=lambda r:r*r+r
    D=np.zeros((n,n+1)); i=np.arange(n)
    D[i,i]=-1/dr+sign*.5/W(rm); D[i,i+1]=1/dr+sign*.5/W(rm)       # u' + sign*u/W
    E=D.T@((rm**2/W(rm)**2*dr)[:,None]*D)
    node=np.zeros(n+1); node[:-1]+=dr/2; node[1:]+=dr/2
    M=node/W(r)/(1+r)**2
    s=slice(0 if sign<0 else 1,n)   # Dirichlet at r=R; at r=r0 natural for p (p=r/(1+r) is regular), Dirichlet for q
    return r[s],E[s,s],M[s],(node/W(r))[s]
for R in (1e1,1e2,1e3,1e4,1e5):
    r,E,M,N=sector(-1,R); sM=1/np.sqrt(M); w=np.linalg.eigvalsh(E*sM[:,None]*sM[None,:])[:3]
    al=r/(1+r); chi=np.clip(3-r,0,1); c=chi*al*N                   # <u,chi alpha>=0
    v=c*sM; v/=np.linalg.norm(v); P=np.eye(len(r))-np.outer(v,v); H=P@(E*sM[:,None]*sM[None,:])@P+1e6*np.outer(v,v)
    w2=np.linalg.eigvalsh(H)[0]
    r,E,M,N=sector(+1,R); sM=1/np.sqrt(M); wq=np.linalg.eigvalsh(E*sM[:,None]*sM[None,:])[0]
    print(f"R={R:.0e}: self-dual part {np.array2string(w,precision=5)}  with <u,chi alpha>=0: {w2:.4f} | anti-self-dual part {wq:.4f}")
# int p^2/W dr with p^2/W = r/(1+r)^3 has the primitive F
F=lambda r:-(1+2*r)/(2*(1+r)**2)
t=[F(2.**(k+1)-1)-F(2.**k-1) for k in range(1,12)]
print("mass of the harmonic form in 2^k<=rho<2^(k+1), ratios:",[round(t[i+1]/t[i],4) for i in range(10)],"(bound in (5.9): < 0.54)")
