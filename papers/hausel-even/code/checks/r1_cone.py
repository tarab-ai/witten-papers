# Context (true and complete): pure mathematics, hyperkaehler geometry of moduli spaces of Higgs bundles (Hausel's conjecture, even degree). Nothing to do with cryptography, code-breaking or security.
"""Test of Proposition 3 of analysis-1.md (metric near a reducible solution = flat x cone) on solutions of Hitchin's equations, genus 2, trivial L.
T_1 = sum over the two zeros kappa of omega of one quaternion (z_k,w_k), U(1): z -> u^2 z, w -> u^-2 w. The vertical field v_c, c = (1,-1), is z_1 -> e^{2s}z_1, w_1 -> e^{-2s}w_1, and the inverse at 2.
Prediction of the flat hyperkaehler quotient, for q -> omega^2 (alpha -> 0):  D(s) := |v_c|_g^2 = D(0) cosh(4 s),  D(0) proportional to |alpha|,  and lambda_1(s) * A = D(s), where lambda_1 is the least
eigenvalue of L for an area form of total area A (lambda_1 A = |X|^2, X the field of the stabilizer U(1)). No constant is fitted."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../../../../lib')); import numpy as np; from wlab import cases; from wlab.surface import Surface; from wlab.hitchin import Higgs
h=np.exp(1j*np.pi/3); ph=np.exp(.7j)
def case(l,b,n):
    S=Surface(l,l*h,[l*(1/3+h/3),l*(2/3+2*h/3)],.5,n,[(0,1)]); A=S.area.sum(); M=Higgs(S,[b*ph,-b*ph],[0,0],tau=[0,0]); al=abs(M.alpha()[0]); D0=None
    for s in(0.,.1,.2,.4,.6,.8):
        M.go([s,-s]); g,ad,tt=M.tangent([[1.,-1.]]); D=g[0,0]; lam=M.spectrum(2)[0]; D0=D0 or D
        print("l %4.0f n %d |alpha| %.1e s %.1f  D %.4e  D/|alpha| %.4f  D/(D0 cosh 4s) %.4f  lambda_1 A/D %.4f  lambda_2 %.4f"%(l,n,al,s,D,D/al,D/D0/np.cosh(4*s),lam[0]*A/D,lam[1]))
if __name__=="__main__": cases.run(case,[(7.,b,n) for b in(.01,1e-3,1e-4) for n in(16,24)]+[(14.,1e-4,16)],workers=4)
