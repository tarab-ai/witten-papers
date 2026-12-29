# Context (true and complete): pure mathematics, hyperkaehler geometry of moduli spaces of Higgs bundles (Hausel's conjecture, even degree). Nothing to do with cryptography, code-breaking or security.
"""Test of Lemma 1, (1.2) and Lemma 3 (b) of analysis-4.md on solutions near a reducible one: genus 2, two pairs of zeros of q, omega = ds.
Model of the construction with C_f = C, F = 1: P = (nabla, phi_f), phi_f = phi + g, g = chi((b^(1/2)+j) sigma - phi), chi = 0 for |s-P_k| < R1 and 1 for > 2 R1, j = c ds (holomorphic, no residues; it stands for j_b).
h = the involution sqrt2 x/|x| of the first eigensection x of L (the splitting of Lemma 2 of analysis-1). delta = |v_1|, delta^2 = lambda_1 A/4.
Error: e1 = [phi_f,phi_f^*]-[phi,phi^*], e2 = dbar phi_f = dbar g. Printed, all divided by the expected power of delta:
o(R1) = max |phi_o|/|b|^(1/2) for R1 < |s-P| < 1.1 R1, over delta;   s-1: max |<h,sigma>/2-1| there, over delta^2;   eo: L^1 norms of the off-diagonal parts of e1, e2, over delta;
ed: L^1 norm of the diagonal part of e2, not divided;   H1, H2 = |int tr(h e1)|, |int tr(h e2)|, over delta^2. H2 by parts, = |int tr(dbar h g)|;
A1, A2 = the same integrals with the absolute value of the integrand, over delta^2.
In genus 2 every solution is invariant under the hyperelliptic involution, which takes h to -h; so with the same R1 at both points H1 = H2 = 0 by symmetry and nothing is tested (first version of this program).
Therefore the second point has the radius rat*R1, rat = 1.4; for comparison one case with rat = 1."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../../../../lib')); import numpy as np; from wlab import cases; from wlab.surface import Surface; from wlab.hitchin import Higgs,mul,inv,dag,SX
h3=np.exp(1j*np.pi/3); ph=np.exp(.7j); tr=lambda a: a[...,0,0]+a[...,1,1]
def case(l,b,s,n,R1s,c,rat=1.4):
    S=Surface(l,l*h3,[l*(1/3+h3/3),l*(2/3+2*h3/3)],.5,n,[(0,1)],hmax=2.); M=Higgs(S,[b*ph,-b*ph],[0,0],tau=[0,0]); M.go([s,-s]); lam,V=M.spectrum(2); d2=lam[0]*S.area.sum()/4; d=np.sqrt(d2)
    v=V[:,0]; k=np.argmax(abs(v)); v=(v*abs(v[k])/v[k]); im=abs(v.imag).max()/abs(v).max(); v=v.real.reshape(-1,3); Hk,X=M._corners(M.H); o=S.chart==-1; T=S.T[o]; Hk=Hk[o]; X=X[o]; Z=S.Z[o]; a=S.area[o]; db=S.dzb[o]; Hi=inv(Hk)
    adj=lambda A: mul(mul(Hi,dag(A)),Hk); nrm=lambda A: np.sqrt(np.maximum(tr(mul(A,adj(A))).real,0)); C=lambda A: mul(A,adj(A))-mul(adj(A),A)
    x=np.einsum('tkm,tkmij->tkij',v[T],X); x=np.sqrt(2)*x/nrm(x)[...,None,None]; kk=np.broadcast_to(SX,Hk.shape); y=kk+adj(kk); sg=np.sqrt(2)*y/nrm(y)[...,None,None]; q=tr(mul(x,sg)).real/2; x=x*np.sign(q.mean()); q=abs(q)
    lm=np.sqrt(1+M.u(Z)); dist=np.min([S.dist(Z,p)/w for p,w in zip(S.P,(1.,rat))],axis=0); off=lambda A,x: (A-mul(mul(x,A),x))/2; dbar=lambda A: np.einsum('tk,tkij->tij',db,A)
    print("l %g n %d |alpha| %.0e s %.1f  lambda_1 %.2e lambda_2 %.4f delta %.3e (imaginary part of x %.0e) rat %.1f"%(l,n,abs(M.alpha()[0]),s,lam[0],lam[1],d,im,rat))
    for R1 in R1s:
        z=np.clip(dist/R1-1,0,1); ch=(z**3*(10-15*z+6*z*z))[...,None,None]; g=ch*((lm+c)[...,None,None]*sg-lm[...,None,None]*kk); f=lm[...,None,None]*kk; e1=C(f+g)-C(f); e2=dbar(g)[:,None]*np.ones((1,3,1,1)); r=(dist>R1)&(dist<1.1*R1); I=lambda F: (a*F.mean(1)).sum()
        t1=tr(mul(x,e1)); t2=tr(mul(dbar(x)[:,None],g)); print("   R1 %.2f c %.3f  o %.3e  s-1 %.3e  eo1 %.3e eo2 %.3e  ed2 %.3e  H1 %.3e A1 %.3e  H2 %.3e A2 %.3e"%(R1,c,nrm(off(kk,x))[r].max()/d,abs(q-1)[r].max()/d2,I(nrm(off(e1,x)))/d,I(nrm(off(e2,x)))/d,I(nrm(e2-off(e2,x))),abs(I(t1))/d2,I(abs(t1))/d2,abs(I(t2))/d2,I(abs(t2))/d2))
if __name__=="__main__": R=(.5,.75,1.,1.4); cases.run(case,[(14.,b,s,16,R,.05) for b,s in((1e-2,.4),(1e-3,.4),(1e-4,.4),(1e-5,.4),(1e-3,.8))]+[(14.,1e-3,.4,24,R,.05),(14.,1e-3,.4,16,R,.005),(14.,1e-3,.4,16,R,.05,1.)],workers=4)
