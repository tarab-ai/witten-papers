# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). Nothing to do with cryptography, code-breaking or security.
# Referee check of genus2.md 5.1: the constant c(Y) for the T^2-invariant forms on {1<|Z|<t} in the Gibbons-Hawking space
# V = (k/2pi) log(t/|Z|)+m, d theta = C dphi^dx, C = -k/2pi. Exact forms a, least primitive e; c = max |e|/|a| = 1/(least non-zero singular value of d).
# Fourier mode j in phi, variable s = log|Z|, mimetic grid (functions and dphi-parts on nodes, ds-parts on midpoints), so d d = 0 exactly.
# Inner end: 'core' = only the classes 1, dx, dx^theta survive at |Z| = 1 (as in W(rho)); 'free' = open end (all classes).
# Norms (density in s): f dx: r^2; f theta: V^2 r^2; f ds dx, f dphi dx: 1/V; f ds theta, f dphi theta: V; ds dphi dx: 1/(r^2V^2); ds dphi theta: 1/r^2;
# f: V r^2; f ds, f dphi: 1; f ds dphi: 1/(r^2 V); times dx^theta: the same as without.
import os
os.environ.setdefault('OMP_NUM_THREADS','2'); os.environ.setdefault('VECLIB_MAXIMUM_THREADS','2')
import numpy as np
def least(D,w_out,w_in,rank):
    A=np.sqrt(w_out)[:,None]*D/np.sqrt(w_in)[None,:]
    s=np.linalg.svd(A,compute_uv=False); return s[rank-1],(s[rank] if rank<len(s) else 0)
def run(t,j,k=2,m=1.,inner='core',n=500):
    L=np.log(t); s=np.linspace(0,L,n+1); h=s[1]-s[0]; sm=(s[1:]+s[:-1])/2
    r=np.exp(s); rm=np.exp(sm); C=-k/(2*np.pi); V=k/(2*np.pi)*(L-s)+m; Vm=k/(2*np.pi)*(L-sm)+m
    wn=np.full(n+1,h); wn[0]=wn[-1]=h/2; wm=np.full(n,h)
    G=(np.diag(np.ones(n),1)-np.eye(n+1))[:n]/h          # d/ds nodes -> midpoints
    Av=(np.diag(np.ones(n),1)+np.eye(n+1))[:n]/2; I=np.eye(n+1); Z=np.zeros
    out={}
    # block (1): degrees 0,1,2.  d f = f' ds + j f dphi (j replaces i j, real); d(f_s ds+f_p dphi) = f_p' - j f_s
    keep0=np.ones(n+1,bool); keepp=np.ones(n+1,bool)
    if inner=='core':
        keepp[0]=False
        if j: keep0[0]=False
    D0=np.vstack([G,j*I[keepp]])[:,keep0]; D1=np.hstack([-j*np.eye(n),G[:,keepp]])
    w0=(V*r*r*wn)[keep0]; w1=np.concatenate([wm,wn[keepp]]); w2=wm/(rm**2*Vm)
    r0=D0.shape[1]-(1 if j==0 else 0); h1=1 if (j==0 and inner=='free') else 0
    r1=D1.shape[1]-r0-h1
    out['1, degree 0->1']=least(D0,w1,w0,r0); out['1, degree 1->2']=least(D1,w2,w1,r1)
    # block (dx,theta): (b,g) -> b_s = b', b_p = j b + C g ; g_s = g', g_p = j g ; then b_sp = b_p' - j b_s - C g_s ; g_sp = g_p' - j g_s
    kb0=np.ones(n+1,bool); kg0=np.ones(n+1,bool); kbp=np.ones(n+1,bool); kgp=np.ones(n+1,bool)
    if inner=='core':
        kg0[0]=False; kbp[0]=False; kgp[0]=False
        if j: kb0[0]=False
    E0=np.block([[G[:,kb0],Z((n,kg0.sum()))],[j*I[np.ix_(kbp,kb0)],C*I[np.ix_(kbp,kg0)]],[Z((n,kb0.sum())),G[:,kg0]],[Z((kgp.sum(),kb0.sum())),j*I[np.ix_(kgp,kg0)]]])
    E1=np.block([[-j*np.eye(n),G[:,kbp],-C*np.eye(n),Z((n,kgp.sum()))],[Z((n,n)),Z((n,kbp.sum())),-j*np.eye(n),G[:,kgp]]])
    # exactness d d = 0 needs C g_s at midpoints = derivative of C g on nodes: true
    assert abs(E1@E0).max()<1e-8/h
    w0=np.concatenate([(r*r*wn)[kb0],(V*V*r*r*wn)[kg0]]); w1=np.concatenate([wm/Vm,(wn/V)[kbp],wm*Vm,(wn*V)[kgp]]); w2=np.concatenate([wm/(rm**2*Vm**2),wm/rm**2])
    r0=E0.shape[1]-(1 if j==0 else 0)                    # kernel: dx
    h2=1 if (j==0 and inner=='free') else 0              # class dphi^theta (dphi^dx is exact)
    r1=E1.shape[1]-r0-h2
    out['(dx,theta), degree 1->2']=least(E0,w1,w0,r0); out['(dx,theta), degree 2->3']=least(E1,w2,w1,r1)
    return out
for inner in ('core','free'):
    print(f"inner end: {inner}.  table: c/t = 1/(t * least non-zero singular value of d); in brackets next singular value / that one (must be ~0)")
    for j in (0,1,2):
        for key in ('1, degree 0->1','1, degree 1->2','(dx,theta), degree 1->2','(dx,theta), degree 2->3'):
            row=[]
            for t in (1e2,1e3,1e4,1e6,1e8):
                a,b=run(t,j,inner=inner)[key]; row.append(f"{1/(t*a):.4f} [{b/a:.0e}]")
            print(f"  j={j} {key:28s}",'  '.join(row))
print("c/t for W(rho), rho < t (V = (1/pi)log(t/|Z|)+1): c/rho against log(t/rho), core end, j=0, block (dx,theta), degree 1->2 : see below")
for q in (0,2,5,10,20,40):
    # V at the outer edge = q/pi + 1  is the same as m -> 1+q/pi
    print("  log(t/rho) =",q," c/rho =",f"{1/(1e4*run(1e4,0,m=1+q/np.pi)['(dx,theta), degree 1->2'][0]):.3f}", " V(rho)^(3/2) =",f"{(1+q/np.pi)**1.5:.2f}")
