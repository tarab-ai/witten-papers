# Mathematics, differential geometry and partial differential equations: calibrated (associative) three-folds in flat seven-space that describe domain walls between vacua of a
# supersymmetric gauge theory (Witten, hep-th/9706109, section 4). Nothing here concerns cryptography, security or code-breaking.
"""Chains of discs D_R with one core of winding l at the origin.  CRITERIA fixed before the runs:
 (N1) two grids agree at fixed points to 1e-2; (N2) theta/pi at fixed x converges as R grows, for BOTH kinds of outer data ('vac': lam of the vacuum e^{i pi l}; 'zero': lam=0, the data of the existence proof);
 (N3) along the axis theta/pi -> l and |vw| -> 1 for 1 << x << R. If theta/pi stays away from l, or the limits for 'vac' and 'zero' differ, there is no wall in the class.
 (N4) recorded for the proof: max of E1=|V|^2/P, E2=|W|^2 P, |vw|, sign of lam, energy E = int e (expected 2 a sin(pi l) in the limit)."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
import numpy as np, time
from solver import Wall
from scipy.interpolate import RectBivariateSpline as RB
def transfer(s0,y0,s1):
    k0=np.sin(np.pi*s0.l) if s0.mode=='vac' else 1.; f=y0[:s0.N]+k0*np.sqrt(s0.x**2+s0.eta**2+2); S0=np.log(s0.r[::s0.Nf]); P0=s0.phi[:s0.Nf]; F=RB(S0,P0,f.reshape(s0.Ns,s0.Nf)); L=RB(S0,P0,y0[s0.N:].reshape(s0.Ns,s0.Nf))
    ls=np.log(s1.r); inn=ls<=S0[-1]; r=np.minimum(ls,S0[-1]); f1=F.ev(r,s1.phi)-k0*np.sqrt(s1.x**2+s1.eta**2+2); la=L.ev(r,s1.phi)
    if s1.mode=='vac': out=~inn; la[out]=np.arctanh(np.cos(np.pi*s1.l)/s1.C[out]) if s1.l<.5 else 0
    f1+=-f1[s1.outer].mean()-s1.R*k0; return np.concatenate([f1,la])
def data(s):
    si=np.sin(np.pi*s.l); co=np.cos(np.pi*s.l) if s.l<.5 else 0; o=s.outer; Nf=s.Nf
    return (-s.R*np.ones(Nf),np.zeros(Nf)) if s.mode=='zero' else (-s.R*si*np.ones(Nf),np.arctanh(co/s.C[o]))
def report(s,y,ok,t0):
    f=s.fields(y); m=s.mid; ax=np.where(s.axis0)[0]; xs=[.3,1,3,10,30,60]; I=lambda q:[float('%.4f'%np.interp(t,s.x[ax],f[q][ax])) for t in xs if t<s.L]
    # energy density e = g_xx - a det D^2 g/(2 rho) + grad u.A grad u/(2 rho) (formula checked in energy_check.py)
    J=s.jets(y); G=np.hypot(J[0],J[1]); la,lx,lh=J[5:8]; det=J[2]*J[4]-J[3]**2; ux=np.sinh(la)/G*(J[0]*J[2]+J[1]*J[3])+np.cosh(la)*G*lx; uh=np.sinh(la)/G*(J[0]*J[3]+J[1]*J[4])+np.cosh(la)*G*lh
    q=(s.a+J[4])*ux**2-2*J[3]*ux*uh+(s.a+J[2])*uh**2; e=J[2]-s.a*det/(2*f['rho'])+q/(2*f['rho']); En=4*np.sum((e*s.W)[m])
    print('a %g l %.4f R %g N %d %d %s ok %s | max u %.4f |vw| %.4f E1 %.5f E2 %.5f min lam %.2g min(a+gxx) %.3f | energy %.4f / 2a sin(pi l) = %.4f, min e %.1e'%(s.a,s.l,s.R,s.Ns,s.Nf,s.mode,ok,f['u'][m].max(),f['z2'][m].max()**.5,f['E1'][m].max(),f['E2'][m].max(),f['la'][m].min(),(s.a+f['gxx'][m]).min(),En,2*s.a*np.sin(np.pi*s.l),e[m].min()),'%.0fs'%(time.time()-t0))
    print('   x =',[x for x in xs if x<s.L],' th/pi',[float('%.4f'%(v/np.pi)) for v in I('th')],'|vw|',[float('%.4f'%v**.5) for v in I('z2')],flush=True)
def chain(a,l,Rs,Ns,Nf,mode,rmin=1e-3):
    t0=time.time(); s=Wall(a,l,Rs[0],Ns,Nf,rmin); s.mode=mode; y,r,ok=s.solve(data(s)); report(s,y,ok,t0); out=[(s,y)]
    for R in Rs[1:]:
        s1=Wall(a,l,R,Ns,Nf,rmin); s1.mode=mode; y1=transfer(s,y,s1); y1,r,it,ok=s1.newton(y1,data(s1)); report(s1,y1,ok,t0)
        if not ok: break
        s,y=s1,y1; out.append((s,y))
    return out
if __name__=='__main__':
    RR=[10.,15.,20.,30.,45.,65.,90.]
    for A in eval(sys.argv[1]): chain(A[0],A[1],RR,*A[2:])
