# Context (true and complete): pure mathematics and mathematical physics.
# T-duality test at order zeta(3): f(z) = Str (E-A^2)^3 (E-9A^2) |K|^-3 with the explicit matrices of all 11d fields (gravity_a1.py), K = d_M + z d_y on Kasner.
import sys,io,contextlib; sys.path.insert(0,__file__.rsplit('/',2)[0]); sys.dont_write_bytecode=True
with contextlib.redirect_stdout(io.StringIO()): import gravity_a1 as g
sys.path.insert(0,__file__.rsplit('/',1)[0])
from kasner import *
def f8(pM,py,rest,z2):             # z^2 may have any sign; returns (1+z2)^(11/2) f = polynomial in z2 of degree 4
    p=np.concatenate([[pM,py],rest]); R=riem(p); E=g.Eop(R); z=complex(z2)**.5          # directions 0=r,1=M,2=y
    k2=1+z2; A={k:(pM*g.J[0,1][k]+z*py*g.J[0,2][k]) for k in g.W}                      # (1/2) D_a K_b J^ab, D_r K_M = p_M
    A2={k:A[k]@A[k]/k2 for k in g.W}
    return (g.Str(lambda k:np.linalg.matrix_power(E[k]-A2[k],3)@(E[k]-9*A2[k]))*k2**4)
def value(Qy,rest):
    pM,py,p,rho,S=exponents(Qy,rest); z2=np.array([-.5,0.,.3,.7,1.2,2.,3.]); v=np.array([f8(pM,py,p,x) for x in z2]); assert np.abs(v.imag).max()<1e-8*np.abs(v).max()
    c=np.linalg.lstsq(z2[:,None]**np.arange(5),v.real,rcond=None)[0]; res=np.abs(z2[:,None]**np.arange(5)@c-v.real).max()/np.abs(v).max()
    return rho**-8*mellin(c,5.5,-12/(S+1)),res,p
if __name__=='__main__':
    for mult,nz,Qz,br in (((6,),1,-.2,0),((6,),1,.3,0),((6,),1,.3,1),((5,),2,.3,0),((5,),2,.2,1)):
        s=solve(mult,Qz,br,nz)
        if s is None: print('no solution',mult,nz,Qz,br); continue
        # with nz>1: A = {y; z | i x nz', ...} uses one z only
        if nz>1:                   # set {Q_y,Q_z,Q_i x nz,u x mult}: solve again with one z
            import scipy.optimize as so
            def eq(x): Qy,u=x; Qi=(Qy+2*Qz)/3; return [Qy+Qz+nz*Qi+mult[0]*u-(2*Qy+6*Qz-1),Qy**2+Qz**2+nz*Qi**2+mult[0]*u*u-1]
            x=so.fsolve(eq,[.8 if br==0 else -.8,0.],xtol=1e-14); Qy,u=x; Qi=(Qy+2*Qz)/3; s=dict(A=(Qy,[Qz]+[Qi]*nz+[u]*mult[0]),B=(Qz,[Qi]*nz+[Qy]+[u]*mult[0])); 
            if max(map(abs,eq(x)))>1e-12: print('no solution',mult,nz,Qz,br); continue
        a=value(*s['A']);b=value(*s['B']); print('A curved %2d: %.12g  B curved %2d: %.12g  ratio %.12f  (fit residuals %.0e %.0e)  sigma %.3f'%(11-(np.abs(a[2])<1e-9).sum(),a[0],11-(np.abs(b[2])<1e-9).sum(),b[0],a[0]/b[0],a[1],b[1],-12/(sum(s['A'][1])+s['A'][0]+1)),flush=True)
