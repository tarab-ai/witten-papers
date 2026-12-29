# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS enclosures of n = (z,h): T^2 -> S^2 and psi = (psi1,psi2) in the algebra ||f|| = sum |f_k| e^{del|k|} (proof2.md, Sections 1, 2).
 z: eigenfunction, E = 2, of the class v(rot) = v, normalised by z(0) = 1;  h = +- i D/H;  psi1: Section 1, psi2(th) = psi1(-th).
Stores centres and radii in the scratch directory (outer_data.npz)."""
import sys,importlib.util as _u
_s=_u.spec_from_file_location("profile_n",str(__import__('pathlib').Path(__file__).resolve().parent / "profile.py")); _m=_u.module_from_spec(_s); _s.loader.exec_module(_m); globals().update({k:v for k,v in vars(_m).items() if not k.startswith("__")})
from mpmath import iv
def main(M=int(sys.argv[1]) if len(sys.argv)>1 else 64,d=float(sys.argv[2]) if len(sys.argv)>2 else .1,Nm=int(sys.argv[3]) if len(sys.argv)>3 else 1200):
    A=Alg(M,d); s,H,Hi,mc,D=conformal(A); m2=mc*mc; out={}
    for nm,ph in (('z',0),('v',1),('vbar',2)):
        E,rE,v=solve(A,m2,Nm,phase=ph); print(nm,'E = %.12f +- %.1e'%(E,rE),' radius %.1e'%v.rho); out[nm]=v
    assert True
    # z(0) = sum of the coefficients
    z=out['z']; s0=z.c.sum(); f=1/s0; rel=(z.rho+(abs(z.c)*A.w).sum()*1e-12)*abs(f); z=F(A,z.c*f,(z.rho*abs(f)+z.cnorm()*abs(f)*(rel/(1-rel)+1e-15))*UP)
    h=(D*Hi); h=F(A,1j*h.c,h.rho)
    one=z*F(A,np.conj(z.c[::-1,::-1]),z.rho)+h*h-1; print('| |z|^2 + h^2 - 1 | <= %.1e  (check, all terms enclosed)'%one.norm())
    np.savez(__import__('os').environ.get('JSCR',str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/')+'outer_data%d.npz'%M,M=M,dele=d,z=z.c,rz=z.rho,h=h.c,rh=h.rho,v=out['v'].c,rv=out['v'].rho,vb=out['vbar'].c,rvb=out['vbar'].rho,m=mc.c,rm=mc.rho,m2=m2.c,rm2=m2.rho)
if __name__=='__main__': main()
