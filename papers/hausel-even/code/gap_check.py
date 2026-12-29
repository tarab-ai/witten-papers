# Context (true and complete): pure mathematics, hyperkaehler geometry: the linearized Hitchin equations near reducible solutions (Hausel's conjecture, even degree). Nothing to do with cryptography.
"""Genus 2, q = (1+u) omega^2 with two pairs of zeros which come together (alpha -> 0). The degree of the bundle has the parity of the sum of the windings.
Expected: even degree, solutions which tend to a reducible one: ONE eigenvalue of L tends to 0, proportional to |alpha| (alpha is quadratic in the distance), the second one stays away from 0.
Odd degree: no eigenvalue tends to 0. Even degree with x = (1/2,1/2), or a flow parameter which keeps away from the reducible solutions: no eigenvalue tends to 0."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../../../lib')); import numpy as np; from wlab import cases; from wlab.surface import Surface; from wlab.hitchin import Higgs
h=np.exp(1j*np.pi/3); w=np.exp(.7j)
def case(name,l,wind,b,n=16):
    S=Surface(l,l*h,[l*(1/3+h/3),l*(2/3+2*h/3)],.5,n,[(0,1)]); M=Higgs(S,[b*w,-b*w],wind,tau=[0,0]); lam,V=M.spectrum(5); c=(V.conj()*V).real.reshape(-1,3,5).sum(1); c=c[:,0]; f=M.f0()
    print("%-34s l %4.0f |alpha| %.0e  |f(0)| %.4f %.4f  x %s  eigenvalues %s  lambda_1/|alpha| %.4f  |x_1| least/largest %.3f"%(name,l,abs(M.alpha()[0]),f[0],f[1],np.round(M.x(),4),np.array2string(lam,precision=6,suppress_small=True),lam[0]/abs(M.alpha()[0]),np.sqrt(c.min()/c.max())))
    return lam
if __name__=="__main__":
    L=[]
    for l in(7.,14.):
        for b in(.05,.01,1e-3,1e-4): L.append(("even degree, windings (0,0)",l,[0,0],b))
        for b in(.05,.01,1e-3): L.append(("odd degree, windings (1,0)",l,[1,0],b)); L.append(("even degree, windings (1,1)",l,[1,1],b))
    cases.run(case,L,workers=4)
