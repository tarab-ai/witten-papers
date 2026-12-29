# Context (true and complete): pure mathematics, hyperkaehler geometry of moduli spaces of Higgs bundles (Hausel's conjecture, even degree). Nothing to do with cryptography, code-breaking or security.
"""Test for report-analysis-2b.md: Lemma 6.1 (c) and Lemma 6.2 (a) of analysis-2.md.
Z = {A = z w^T, z.w = 0} in gl(n,C), n = 2g-2; B = |A|^(-1/2) A.
(1) An isomorphism (s,A) -> (s1,A1) of C^a x Z near 0 which preserves A = 0:
    A1 = (1+f(s,A)) G A G^(-1), or the same with A^T in place of A (half of the cases: z and w are exchanged, so this one has no lift to (z,w) which commutes with U(1)),
    G = exp(M0 + sum s_i M_i + sum A_jk N_jk),  s1 = s + quadratic polynomial in (s,A) + linear in A. The lift is not used.
    Claim: |ds1|^2 + |dB1|^2 is between c and C times |ds|^2 + |dB|^2 on the tangent spaces, for |A| -> 0 and base points s in a ball, and
    |dA1| <= C(|dA| + |A||ds|), |dB1| <= C(|dB| + |A|^(1/2)|ds|).
(2) The formula B' = M B - B Re<B,MB>/(2|B|^2) for A' = M A, against a difference quotient.
Derivatives of the map by central differences along curves in Z (z and w are moved, z.w = 0 is kept)."""
import numpy as np
from scipy.linalg import expm
rng=np.random.default_rng(5); cr=lambda *s:rng.normal(size=s)+1j*rng.normal(size=s)
Bof=lambda A:A/np.linalg.norm(A)**.5
def tangent(z,w):                                                   # orthonormal basis (over R) of the tangent vectors (a,b) with a.w + z.b = 0, orthogonal to C(z,-w)
    n=len(z); C=lambda u:(u[:n]+1j*u[2*n:3*n],u[n:2*n]+1j*u[3*n:])
    def row(u): a,b=C(u); p=a@w+z@b; q=np.vdot(z,a)-np.vdot(w,b); return [p.real,p.imag,q.real,q.imag]
    A=np.array([row(u) for u in np.eye(4*n)]).T; return [C(k) for k in np.linalg.svd(A)[2][4:]]
def curve(z,w,a,b,e):                                               # a point of {z.w = 0} near (z + e a, w + e b); correction of the order e^2
    z1=z+e*a; w1=w+e*b; return z1,w1-(z1@w1)/np.vdot(z1,z1)*z1.conj()
def model(n,a,size):
    M0=cr(n,n)*size; Ms=cr(a,n,n)*size; N=cr(n*n,n,n)*size/n; f1=cr(a)*size; f2=cr(n*n)*size/n; Q=cr(a,a,a)*size/a; L=cr(a,n*n)*size/n; R=cr(a,a,n*n)*size/n
    def F(s,A,T=False):
        v=A.ravel(); G=expm(M0+np.tensordot(s,Ms,1)+np.tensordot(v,N,1)); return s+Q@s@s+L@v+np.einsum('ijk,j,k->i',R,s,v),(1+f1@s+f2@v)*G@(A.T if T else A)@np.linalg.inv(G)
    return F
ok=True; worst={}
for g in(2,3,4):
    n=2*g-2; a=2*g; F0=model(n,a,.12)
    for r in(.3,1e-2,1e-4,1e-6,1e-8):                                # r = |z|=|w|, |A| = r^2
        lo,hi,c1,c2=9e9,0,0,0
        for rep in range(12):
            F=lambda s,A,T=rep%2==1:F0(s,A,T)
            s=cr(a); s*=.5*rng.random()/np.linalg.norm(s); z=cr(n); w=cr(n); w-=(z@w)/np.vdot(z,z)*z.conj(); q=rng.uniform(.95,1.05); z*=r*q/np.linalg.norm(z); w*=r/q/np.linalg.norm(w)
            h=1e-5; A=np.outer(z,w); dA=[];J0=[];J1=[];D1=[]
            for i in range(2*a):                                    # directions in s
                e=np.zeros(a,complex); e[i%a]=1j if i>=a else 1; p=F(s+h*e,A); m=F(s-h*e,A); J0.append(np.concatenate([e,0*A.ravel()])); dA.append(0*A.ravel()); D1.append((p[1]-m[1]).ravel()/(2*h)); J1.append(np.concatenate([p[0]-m[0],(Bof(p[1])-Bof(m[1])).ravel()])/(2*h))
            for u,v in tangent(z,w):                                # directions in Z, step h*r
                x=curve(z,w,u,v,h*r); y=curve(z,w,u,v,-h*r); Ap,Am=np.outer(*x),np.outer(*y); p=F(s,Ap); m=F(s,Am); k=2*h*r
                J0.append(np.concatenate([0*s,(Bof(Ap)-Bof(Am)).ravel()/k])); dA.append((Ap-Am).ravel()/k); D1.append((p[1]-m[1]).ravel()/k); J1.append(np.concatenate([(p[0]-m[0]),(Bof(p[1])-Bof(m[1])).ravel()])/k)
            J0,J1,dA,D1=map(np.array,(J0,J1,dA,D1)); gr=lambda J:(J.conj()@J.T).real
            G0,G1=gr(J0),gr(J1); L=np.linalg.inv(np.linalg.cholesky(G0)); ev=np.linalg.eigvalsh(L@G1@L.T); lo=min(lo,ev[0]); hi=max(hi,ev[-1])
            nA=r*r; S=np.zeros_like(G0); S[:2*a,:2*a]=np.eye(2*a)
            def top(X,Y): L=np.linalg.inv(np.linalg.cholesky(Y)); return np.linalg.eigvalsh(L@X@L.T)[-1]**.5
            c1=max(c1,top(gr(D1),gr(dA)+nA**2*S)); JB=J1[:,a:]; J0B=J0[:,a:]; c2=max(c2,top(gr(JB),gr(J0B)+nA*S))
        good=lo>.05 and hi<20 and c1<20 and c2<20; ok&=good; worst.setdefault(g,[]).append((lo,hi,c1,c2))
        print("genus %d, |A| = %.0e: (|ds1|^2+|dB1|^2)/(|ds|^2+|dB|^2) in [%.3f, %.3f]; |dA1| <= %.3f (|dA|+|A||ds|); |dB1| <= %.3f (|dB|+|A|^(1/2)|ds|)"%(g,r*r,lo,hi,c1,c2))
for g,W in worst.items(): W=np.array(W[1:]); d=np.ptp(W,0)/W.mean(0); ok&=d.max()<.6; print("genus %d: variation of the four constants for |A| from 1e-4 to 1e-16 (random points): %s"%(g,np.round(d,2)))
e=0
for n in(2,4,6):
    for r in(1,1e-3):
        z=cr(n); w=cr(n); w-=(z@w)/np.vdot(z,z)*z.conj(); A=np.outer(z,w)*r; X=cr(n,n); lam=cr()*1.; M=X-np.trace(X)/n*np.eye(n)       # A -> exp(hM) A : the formula does not need that Z is preserved
        h=1e-5; num=(Bof(expm(h*M)@A)-Bof(expm(-h*M)@A))/(2*h); B=Bof(A); f=M@B-B*np.vdot(B,M@B).real/(2*np.linalg.norm(B)**2); e=max(e,np.linalg.norm(num-f)/np.linalg.norm(f))
ok&=e<1e-7; print("formula for B' in Lemma 6.2: relative difference from the difference quotient %.1e"%e)
print("ALL RIGHT" if ok else "SOMETHING DIFFERS")
