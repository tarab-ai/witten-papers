# Context (true and complete): pure mathematics, hyperkaehler geometry of moduli spaces of Higgs bundles (Hausel's conjecture, even degree). Nothing to do with cryptography, code-breaking or security.
"""Test of Lemma 1 of analysis-1.md with the area form of sigma_* (|dzeta|^2 on the discs, |ds|^2/max(1,rho)^2 outside), for growing t (l = size of the torus, t proportional to l), near a reducible
solution. Expected: lambda_2 (log t)^2 bounded from below; lambda_1 = O(|alpha|). Also the length of the first two eigensections: |x_1| nearly constant; |x_2| not (so there is no second parallel one)."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../../../../lib')); import numpy as np; from wlab import cases; from wlab.surface import Surface; from wlab.hitchin import Higgs
h=np.exp(1j*np.pi/3); ph=np.exp(.7j)
def case(l,b,n,hmax):
    P=[l*(1/3+h/3),l*(2/3+2*h/3)]; S=Surface(l,l*h,P,.5,n,[(0,1)],hmax=hmax); M=Higgs(S,[b*ph,-b*ph],[0,0],tau=[0,0]); c=S.Z.mean(1); o=S.chart==-1; rho=np.min([S.dist(c,p) for p in S.P],axis=0); a=S.area.copy(); a[o]/=np.maximum(1,rho[o])**2
    lam,V=M.spectrum(4,area=a); r=(V.conj()*V).real.reshape(-1,3,4).sum(1)**.5; L=np.log(l)
    print("l %4.0f nodes %7d |alpha| %.1e area(sigma_*) %.3f  lambda %s  lambda_2 (log l)^2 %.4f  lambda_1 A/|alpha| %.4f  least/largest length of x_1 %.4f, x_2 %.4f"%(l,S.n,abs(M.alpha()[0]),a.sum(),np.array2string(lam,precision=6),lam[1]*L*L,lam[0]*a.sum()/abs(M.alpha()[0]),r[:,0].min()/r[:,0].max(),r[:,1].min()/r[:,1].max()))
if __name__=="__main__": cases.run(case,[(l,b,12,hm) for l,hm in((3.5,3.),(7.,4.),(14.,6.),(28.,10.),(56.,18.),(112.,30.)) for b in(1e-4,)],workers=3)
