# Context (true and complete): pure mathematics, hyperkaehler geometry of moduli spaces of Higgs bundles (Hausel's conjecture, even degree). Nothing to do with cryptography, code-breaking or security.
"""Test of the definable embedding of the cone Z = mu^(-1)(0)/U(1), T_1 = H^n (n = 2g-2), used in analysis-2.md, Section 5: v = (z, conj w) in C^(2n), U(1) by scalars, X(v) = v v^*/|v|.
Claim: the pull-back of the Euclidean metric is dr^2 + 2 r^2 g_Lambda, i.e. relative to the quotient metric of C^(2n)/U(1) its eigenvalues are 1 (radial) and 2 (all other directions).
Also: (a) an analytic (quadratic) embedding v v^* is NOT bi-Lipschitz (ratio ~ |v|^2); (b) mu^(-1)(0) = {z.w = 0, |z| = |w|}, and dmu has rank 3 off 0;
(c) the map used in Lemma 6.1 of analysis-2.md, B = |A|^(-1/2) A with A = z w^T holomorphic: the eigenvalues of |dB|^2 relative to the quotient metric are 1/2 (radial), 1 and 2; also at points where |z|, |w| differ by 10 per cent
and only z.w = 0 (this is needed because the solutions satisfy nu = 0, not mu = 0): then for vectors orthogonal to X and IX all eigenvalues lie in [0.4, 2.5]."""
import numpy as np
rng=np.random.default_rng(1)
def pt(n,r):                                                        # a point of mu^(-1)(0) of length r
    z=rng.normal(size=n)+1j*rng.normal(size=n); w=rng.normal(size=n)+1j*rng.normal(size=n); w-=(z@w)/(z@z.conj())*z.conj(); z/=np.linalg.norm(z); w/=np.linalg.norm(w)
    return np.concatenate([z,w.conj()])*r/np.sqrt(2)
def dX(v,e,k):                                                      # derivative of v v^*/|v|^k
    r=np.linalg.norm(v); M=np.outer(v,v.conj()); return (np.outer(e,v.conj())+np.outer(v,e.conj()))/r**k-k*(v.conj()@e).real/r**(k+2)*M
ok=True
for g in range(2,7):
    n=2*g-2
    for r in(1.,1e-3):
        v=pt(n,r); z,w=v[:n],v[n:].conj(); J=1j*v
        # tangent space of mu^(-1)(0) orthogonal to the orbit: kernel of (d(z.w), d(|z|^2-|w|^2), <.,iv>) in R^(4n)
        E=np.eye(4*n); C=lambda u:u[:2*n]+1j*u[2*n:]
        def row(u): e=C(u); a,b=e[:n],e[n:].conj(); q=a@w+z@b; return [q.real,q.imag,(z.conj()@a).real-(w.conj()@b).real,(J.conj()@e).real]
        A=np.array([row(u) for u in E]).T; s=np.linalg.svd(A/r,compute_uv=False); K=np.linalg.svd(A)[2][4:]
        def spec(k): D=[dX(v,C(u),k) for u in K]; return np.linalg.eigvalsh(np.array([[np.vdot(a,b).real for b in D] for a in D]))
        e1=spec(1); e0=spec(0); good=len(K)==8*g-12 and s[-1]>.1 and abs(e1[0]-1)<1e-9 and np.abs(e1[1:]-2).max()<1e-9; ok&=good
        print("genus %d r %.0e: dim %d (8g-12 = %d), least singular value of dmu/r %.3f, eigenvalues for v v*/|v|: %.6f, %.6f..%.6f; for v v*: %.1e..%.1e"%(g,r,len(K),8*g-12,s[-1],e1[0],e1[1],e1[-1],e0[0],e0[-1]))
def dB(z,w,a,b):                                                      # derivative of |A|^(-1/2) A, A = z w^T, in the direction (a, b)
    A=np.outer(z,w); D=np.outer(a,w)+np.outer(z,b); n=np.linalg.norm(A); return D/n**.5-.5*A*np.vdot(A,D).real/n**2.5
for g in range(2,7):
    n=2*g-2
    for q in(1.,1.1):
        v=pt(n,1.); z,w=v[:n]*q,v[n:].conj()/q; C=lambda u:(u[:n]+1j*u[2*n:3*n],u[n:2*n]+1j*u[3*n:])
        def row(u): a,b=C(u); c=a@w+z@b; return [c.real,c.imag,(z.conj()@a-w.conj()@b).real,(z.conj()@a-w.conj()@b).imag]      # d(z.w) = 0; orthogonal to IX = (-z,w) and to X = (iz,-iw)
        A=np.array([row(u) for u in np.eye(4*n)]).T; K=np.linalg.svd(A)[2][4:]; D=[dB(z,w,*C(u)) for u in K]
        e=np.linalg.eigvalsh(np.array([[np.vdot(a,b).real for b in D] for a in D])); good=e[0]>.4 and e[-1]<2.5 and (q>1 or np.abs(e[:,None]-np.array([.5,1,2])).min(1).max()<1e-9); ok&=good
        print("genus %d, |z|/|w| = %.2f: eigenvalues of |dB|^2: %.4f .. %.4f, different values %s"%(g,q*q,e[0],e[-1],sorted(set(np.round(e,4)))[:4]))
print("ALL RIGHT" if ok else "SOMETHING DIFFERS")
