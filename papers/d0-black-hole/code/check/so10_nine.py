# Context (true and complete): pure mathematics and mathematical physics.
# Nine curved directions: SO(10) gauge with T-Z(v) against the light-cone gauge with T, same Kasner background, K=d_M+z d_y. Integral = Mellin transform as in kasner.py.
import sys; sys.dont_write_bytecode=True; sys.path.insert(0,__file__.rsplit('/',1)[0])
from so10_kasner import *
import importlib.util
def six(pM,br=0):                    # p_M+p_y+6u=1, squares 1
    a=1-pM; b=1-pM**2; A=42.; B=-12*a; C=a*a-b; u=(-B+(-1)**br*(B*B-4*A*C)**.5)/(2*A); return a-6*u,u
if __name__=='__main__':
    import lc_kasner as lc
    for pM,br in ((-.45,1),):
        py,u=six(pM,br); ps={3:pM,0:py,2:0.}; ps.update({a:u for a in range(4,10)}); rho=1+pM/2; sg=-10*rho/(py-pM); print('p_M %.4f p_y %.4f u %.4f sigma %.3f'%(pM,py,u,sg),flush=True)
        o,t=poly(ps,1,6); c,res=lc.poly(pM,py,[u]*6); m0=mellin(c,8.5,sg); print('radial integral, light-cone gauge: %.12g  (fit residual %.0e)'%(m0,res))
        for nm,(d,r) in zip(('T-Z(v)','T alone'),o): v,big=mell(d,sg); print('radial integral, SO(10) gauge, %-7s: %.12g  ratio %.10f   (fit residual %.0e, largest term %.1e)'%(nm,v,v/m0,r,big),flush=True)
