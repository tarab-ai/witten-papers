# Context (true and complete): pure mathematics and mathematical physics.
# Ten curved directions: geometry A (only w flat) in the SO(10) gauge with T-Z(v), against the T-dual geometry B with nz+1 flat directions in the light-cone gauge with T.
# Set {Q} = {Q_y, Q_z, Q_i x nz, u x mult}, Q_i=(Q_y+2Q_z)/3: A = (RR leg Q_y, flat Q_z), B = (RR leg Q_z, flat Q_i x nz). Prediction: rho_A^-12 Mellin_A = rho_B^-12 Mellin_B.
import sys; sys.dont_write_bytecode=True; sys.path.insert(0,__file__.rsplit('/',1)[0])
from so10_kasner import *
import scipy.optimize as so, warnings; warnings.simplefilter("ignore")
def sets(nz,mult,Qz,guess):
    def eq(x): Qy,u=x; Qi=(Qy+2*Qz)/3; return [Qy+Qz+nz*Qi+mult*u-(2*Qy+6*Qz-1),Qy**2+Qz**2+nz*Qi**2+mult*u*u-1]
    x=so.fsolve(eq,guess,xtol=1e-14)
    if max(map(abs,eq(x)))>1e-11: return None
    Qy,u=x; return Qy,Qz,(Qy+2*Qz)/3,u
if __name__=='__main__':
    import lc_kasner as lc
    if sys.argv[1]=='scan':
        for nz,mult in ((2,5),(6,1)):
            seen=set()
            for Qz in np.arange(-.6,.85,.1):
                for g in itertools.product((-.9,-.3,.3,.9),(-.9,0.,.9)):
                    with np.errstate(all='ignore'):
                        import warnings; warnings.simplefilter('ignore'); q=sets(nz,mult,Qz,g)
                    if q is None or tuple(np.round(q,6)) in seen: continue
                    seen.add(tuple(np.round(q,6))); Qy,Qz_,Qi,u=q; a=exponents(Qy,[Qz]+[Qi]*nz+[u]*mult); b=exponents(Qz,[Qi]*nz+[Qy]+[u]*mult)
                    print('nz %d Qz %.1f guess %s: A p_M %.3f p_y %.3f p_i %.3f u %.3f (flat %.0e) | B p_M %.3f p_y %.3f other %.3f u %.3f | sigma %.3f'%(nz,Qz,g,a[0],a[1],a[2][1],a[2][-1],a[2][0],b[0],b[1],b[2][nz],b[2][-1],-20/(a[4]+1)))
    else:
        nz,mult=int(sys.argv[1]),int(sys.argv[2]); Qz=float(sys.argv[3]); g=(float(sys.argv[4]),float(sys.argv[5])); Qy,Qz,Qi,u=sets(nz,mult,Qz,g)
        pM,py,p,rho,S=exponents(Qy,[Qz]+[Qi]*nz+[u]*mult); pi_,pu=p[1],p[-1]; sg=-20/(S+1)
        print('A: p_M %.6f p_y %.6f p_i %.6f (x%d) u %.6f (x%d), flat %.0e ; sigma %.4f'%(pM,py,pi_,nz,pu,mult,p[0],sg),flush=True)
        ps={3:pM,0:py,2:pu}; ps.update({a:(pi_ if a<4+nz else pu) for a in range(4,10)}); o,t=poly(ps,mult,nz); print('fields %.0f s, insertion %.0f s'%t)
        b=lc.value(Qz,[Qi]*nz+[Qy]+[u]*mult); pMb,pyb,pb,rb,_=exponents(Qz,[Qi]*nz+[Qy]+[u]*mult)
        print('B: p_M %.6f p_y %.6f rest'%(pMb,pyb),np.round(pb,6),' light-cone value rho^-12 Mellin = %.12g (residual %.0e)'%(b[0],b[1]))
        for nm,(d,r) in zip(('T-Z(v)','T alone'),o): v,big=mell(d,sg); print('A, SO(10) gauge, %-7s: rho^-12 Mellin = %.12g   ratio to B = %.10f   (fit residual %.0e, largest term %.1e)'%(nm,rho**-12*v,rho**-12*v/b[0],r,rho**-12*big),flush=True)
