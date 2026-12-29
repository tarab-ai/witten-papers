# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). It has nothing to do with cryptography,
# code-breaking or security.
# Referee's own test of (P), (2.1), (2.2) of genus2-metric.md and of int f = 0 for the glued form (not the author's code).
import mpmath as mp, sympy as sp, random
mp.mp.dps = 30
random.seed(11)
# --- 1. (2.2) for every n, by algebra: det(sJ+1) with J = 1-lam q e e^T gives the mixed terms.
n,i,l,q=sp.symbols('n i lam q')
C=sp.binomial
for N in range(1,7):
    s=sp.Symbol('s'); pol=sp.expand((1+s)**(N-1)*(s*(1-l*q)+1))
    tot=sum(sp.simplify(pol.coeff(s,k)/C(N,k)) for k in range(N+1))
    assert sp.simplify(tot-(N+1)*(1-l*q/2))==0
print("1. sum_i w_sf^i w_mod^(n-i) = (n+1)! (1-lam h''/2) for n = 1..6: true")
x=sp.Symbol('x'); h=sp.Function('h')(x); g=(h-l*h.diff(x)**2/2)*(1-l*h.diff(x,2)/2)-h
prim=-l/2*h*h.diff(x)+l**2/12*h.diff(x)**3
print("   v(1-lam h''/2) - h - d/dx(-lam h h'/2+lam^2 h'^3/12) =",sp.simplify(sp.expand(g-prim.diff(x))),"  => E(v) = const*int h dx = 0")

# --- 2. v = h-lam h'^2/2 is the potential on the TOTAL space (all components, not only along the fibre)
# V = V0(Z)+P(Z1,x1)e11, P = (1/pi) sum_c sum_{m>=1} cos(2 pi m(x1-c)) K0(2 pi m|Z1|); F_xx+4F_{Z Zbar}=0, K = F-x.y, y = F_x
M=3   # every single mode solves the linear equation, so a finite sum is an exact test; no truncation error
def osc(cs,rho,x1,der):
    s=mp.mpf(0)
    for c in cs:
        for m in range(1,M+1):
            w=2*mp.pi*m; amp=mp.besselk(0,w*rho)/mp.pi/w**2       # h = sum amp*cos, h'' = -P
            th=w*(x1-c)
            s+=amp*(mp.cos(th) if der==0 else -w*mp.sin(th) if der==1 else -w*w*mp.cos(th))
    return s
class Model:
    # prepotential: tau_11 = -i k/(2pi)*... ; we take Im tau (Z) = harmonic matrix = Im of the Hessian of a holomorphic function
    def __init__(s,n,cs,C0): s.n=n; s.cs=cs; s.C0=C0; s.k=len(cs)
    # F0(Z) = (i C0/2)Z1^2 - (i k/2pi)(Z1^2 log Z1 -3/2 Z1^2)/2 ... Hessian_11 = i(C0-(k/2pi) log Z1), + b Z1^2 Z2/2 + i e Z2^2/2
    def tau(s,Z):
        t11=1j*(s.C0-s.k/(2*mp.pi)*mp.log(Z[0]))
        if s.n==1: return mp.matrix([[t11]])
        b=mp.mpc('0.13','0.21')
        return mp.matrix([[t11+b*Z[1],b*Z[0]],[b*Z[0],mp.mpc(0,'1.3')]])
    def dF(s,Z):
        L=mp.log(Z[0]); d1=1j*(s.C0*Z[0]-s.k/(2*mp.pi)*(Z[0]*L-Z[0]))
        if s.n==1: return [d1]
        b=mp.mpc('0.13','0.21'); return [d1+b*Z[0]*Z[1], b*Z[0]**2/2+mp.mpc(0,'1.3')*Z[1]]
    def im(s,Z): return s.tau(Z).apply(mp.im)
    def kB(s,Z): # 4 d_i dbar_j k = Im tau_ij
        d=s.dF(Z); return sum(mp.im(mp.conj(Z[j])*d[j]) for j in range(s.n))/4
    def Ksf(s,Z,y):
        V=s.im(Z); xs=-(V**-1)*y; return (y.T*(V**-1)*y)[0]/2+s.kB(Z), xs
    def v(s,Z,y):
        V=s.im(Z); Vi=V**-1; xs=-(Vi*y); lam=Vi[0,0]; rho=abs(Z[0])
        # x_1 - lam h'(x_1) = xs_1
        f=lambda t: t-lam*osc(s.cs,rho,t,1)-xs[0]
        t=mp.findroot(f,xs[0])
        return osc(s.cs,rho,t,0)-lam*osc(s.cs,rho,t,1)**2/2, 1-lam*osc(s.cs,rho,t,2)
def cplx_hess(K,Z,y,h=mp.mpf('1e-6')):
    # K depends on Z (complex) and y = Im w (invariant in Re w): K_{w wbar}=K_yy/4, K_{Z wbar} = (i/2) K_{Z y}
    n=len(Z); N=2*n
    def at(dz,dy):
        return K([Z[j]+dz[j] for j in range(n)], mp.matrix([y[j]+dy[j] for j in range(n)]))
    import itertools
    dirs=[(j,1) for j in range(n)]+[(j,1j) for j in range(n)]+[(j,None) for j in range(n)]
    def pt(c):
        dz=[mp.mpc(0)]*n; dy=[mp.mpf(0)]*n
        for (j,t),a in c:
            if t is None: dy[j]+=a*h
            else: dz[j]+=t*a*h
        return at(dz,dy)
    k0=pt([]); R=mp.matrix(3*n)
    # 4th order in the diagonal, 2nd order cross with Richardson is not needed at 30 digits and h=1e-6
    for p in range(3*n):
        for r in range(p,3*n):
            if p==r: val=(pt([(dirs[p],1)])-2*k0+pt([(dirs[p],-1)]))/h**2
            else: val=(pt([(dirs[p],1),(dirs[r],1)])-pt([(dirs[p],1),(dirs[r],-1)])-pt([(dirs[p],-1),(dirs[r],1)])+pt([(dirs[p],-1),(dirs[r],-1)]))/(4*h**2)
            R[p,r]=val; R[r,p]=val
    H=mp.matrix(N)
    for a in range(n):
        for b in range(n):
            H[a,b]=(R[a,b]+R[n+a,n+b]+1j*(R[a,n+b]-R[n+a,b]))/4
            zy=(R[a,2*n+b]-1j*R[n+a,2*n+b])/2       # K_{Z_a y_b}
            H[a,n+b]=1j/2*zy; H[n+b,a]=mp.conj(1j/2*zy)
            H[n+a,n+b]=R[2*n+a,2*n+b]/4
    return H
def det(H): return mp.re(mp.det(H))
import sys; sys.stdout.reconfigure(line_buffering=True)
print("2. determinant of the complex Hessian, relative to the semi-flat one, for K_sf+v (must be 1) and K_sf+v/2 (need not be):")
for nn,cs,C0 in ((1,[mp.mpf(1)/2],1),(1,[mp.mpf(0),mp.mpf(1)/2],mp.mpf('1.4')),(2,[mp.mpf(1)/2],1),(2,[mp.mpf(0),mp.mpf(1)/2],mp.mpf('1.4'))):
    m=Model(nn,cs,C0)
    for _ in range(2):
        Z=[mp.mpc(random.uniform(.12,.4),random.uniform(-.3,.3)),mp.mpc(random.uniform(-.5,.5),random.uniform(-.5,.5))][:nn]
        V=m.im(Z); xs=mp.matrix([random.uniform(-.45,.45) for _ in range(nn)]); y=-(V*xs)
        D0=det(cplx_hess(lambda z,yy:m.Ksf(z,yy)[0],Z,y)); D1=det(cplx_hess(lambda z,yy:m.Ksf(z,yy)[0]+m.v(z,yy)[0],Z,y))
        D2=det(cplx_hess(lambda z,yy:m.Ksf(z,yy)[0]+m.v(z,yy)[0]/2,Z,y))
        print("   n =",nn,"centres",[mp.nstr(c,2) for c in cs],"|Z1| =",mp.nstr(abs(Z[0]),3)," mod:",mp.nstr(D1/D0-1,3),"  half:",mp.nstr(D2/D0-1,3),"  v =",mp.nstr(m.v(Z,y)[0],3))

# --- 3. glued form w_sf+dd^c(chi v), chi=chi(|Z|), one centre: f is not small, int f w_gl^2 = 0, E(chi v) = (chi-chi^2)e(v)
mp.mp.dps=20
m=Model(1,[mp.mpf(1)/2],1)
def bump(t):
    if t<=0: return mp.mpf(1)
    if t>=1: return mp.mpf(0)
    a=mp.e**(-1/(1-t)); b=mp.e**(-1/t); return a/(a+b)
r0,r1=mp.mpf('.15'),mp.mpf('.55')
chi=lambda z: bump((abs(z)-r0)/(r1-r0))
import numpy as np
def gl(z,yy): return m.Ksf(z,yy)[0]+chi(z[0])*m.v(z,yy)[0]
Nr,Nx=24,16; gx,gw=np.polynomial.legendre.leggauss(Nr); tot=mp.mpf(0); absd=mp.mpf(0); mx=0
for a,wg in zip(gx,gw):
    rho=(r0+r1)/2+(r1-r0)/2*mp.mpf(float(a)); V0=m.im([mp.mpc(rho)])[0]
    for k in range(Nx):
        xs=mp.mpf(k)/Nx-mp.mpf(1)/2+mp.mpf('0.013'); y=mp.matrix([-V0*xs]); Z=[mp.mpc(rho)]
        d0=mp.mpf(1)/16*1  # semi-flat determinant is constant: K_ZZbar K_yy/4 -.. = (V0/4)(1/V0)/4
        dg=det(cplx_hess(gl,Z,y,mp.mpf('1e-4'))); W=mp.mpf(float(wg))*(r1-r0)/2*rho*V0/Nx
        tot+=W*(d0-dg); absd+=W*abs(d0-dg); mx=max(mx,abs(d0/dg-1))
print("3. glued shell: max|f| = %s, int|f| = %s, int f = %s"%(mp.nstr(mx,3),mp.nstr(absd,3),mp.nstr(tot,3)))
# the wrong normalisation (fibre mean of v = 0 for dx_sf) as a control
def gl2(z,yy):
    return gl(z,yy)
def e_v(rho):
    V0=m.im([mp.mpc(rho)])[0]; lam=1/V0
    # v-mean for dx_sf = (1-lam h'')dx, e = 2 mean
    f=lambda t:(osc(m.cs,rho,t,0)-lam*osc(m.cs,rho,t,1)**2/2)*(1-lam*osc(m.cs,rho,t,2))
    return 2*sum(f(mp.mpf(k)/64) for k in range(64))/64
def E_chi(rho,c):
    V0=m.im([mp.mpc(rho)])[0]; lam=1/V0; N=128; s=mp.mpf(0)
    # E = int chi v (2 dx_sf + chi (dx-dx_sf))
    for k in range(N):
        t=mp.mpf(k)/N; vv=osc(m.cs,rho,t,0)-lam*osc(m.cs,rho,t,1)**2/2; q2=osc(m.cs,rho,t,2)
        s+=c*vv*(2*(1-lam*q2)+c*lam*q2)
    return s/N
for rho in (mp.mpf('.15'),mp.mpf('.3')):
    print("   |Z| =",mp.nstr(rho,2)," e(v) = ",mp.nstr(e_v(rho),6),"  E(chi v)-(chi-chi^2)e(v) for chi=.3,.7,1:",[mp.nstr(E_chi(rho,mp.mpf(c))-(mp.mpf(c)-mp.mpf(c)**2)*e_v(rho),2) for c in ('.3','.7','1')])
