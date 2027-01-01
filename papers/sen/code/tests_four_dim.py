"""Context (true and complete): this is mathematics, hyperkaehler geometry: L2 harmonic forms on the moduli spaces of SU(2) monopoles
(Sen's conjecture, hep-th/9402032), here tests on four-dimensional examples. Nothing in it concerns cryptography, code-breaking or security.
1. Taub-NUT, rotation X = d_phi + c d_tau: fixed point + the two ends of the axis; the free constant C of a_0 drops out only in the total.
2. Gibbons-Hawking spaces, k centres on a line: Gram matrix of the forms d((V_i/V)(dtau+alpha)-alpha_i), epsilon = 1 (ALF) and 0 (ALE).
3. growth of the smallest primitive on the ball of radius R.
4. Atiyah-Hitchin: decay of the form, a_0 at infinity, int phi^phi against the fixed-point formula."""
import numpy as np, sympy as sp
from scipy.integrate import solve_ivp, quad, dblquad
# ---------- 1
m,c,C=sp.symbols('m c C',positive=True)
bp,bm=c+m,c-m                                    # length of X on the two ends of the axis
rho,b=sp.symbols('rho b',positive=True)
f=rho**2/(rho**2+b**2); g=b/(rho**2+b**2)        # th = f dphi + g dtau' near the axis
end=sp.integrate(sp.simplify(g*sp.diff(f,rho)-f*sp.diff(g,rho)),(rho,0,sp.oo))
print('1. int th^dth over the end / (period of phi, tau) =',sp.simplify(end),' (expected 1/b)')
fixed=(2*sp.pi)**2*C**2/((bp/(2*m))*(bm/(2*m)))
ends=(2*sp.pi)*(4*sp.pi*m)*((C-bp)**2/bp-(C-bm)**2/bm)
print('   fixed point:',sp.simplify(fixed)); print('   ends of the axis:',sp.simplify(ends))
print('   total:',sp.simplify(fixed+ends),'  |int Omega^Omega| = (4 pi m)^2 =',sp.expand((4*sp.pi*m)**2))
print('   ends vanish only for C = c+m and C = c-m at once: impossible for m > 0')
# ---------- 2   V = eps + sum 1/(2|x-x_i|), tau of period 2 pi; int F_i^F_j / (4 pi^2) = - sum_p a_i(p)a_j(p) + (a_i a_j at infinity)
def gram(k,eps,z):
    # F_i^F_j = d[(V_i/V)...]; density in R^3: 2 V grad(V_i/V).grad(V_j/V); integrate over tau
    def dens(r,zz,i,j):
        d=np.sqrt(r*r+(zz-z)**2); vi=1/(2*d); V=eps+vi.sum()
        gr=-r/(2*d**3); gz=-(zz-z)/(2*d**3)
        Gr,Gz=gr.sum(),gz.sum()
        u=lambda n:((gr[n]*V-vi[n]*Gr)/V**2,(gz[n]*V-vi[n]*Gz)/V**2)
        a,bb=u(i),u(j)
        return 2*V*(a[0]*bb[0]+a[1]*bb[1])*2*np.pi*r*2*np.pi
    G=np.zeros((k,k))
    # grid adapted to the centres: sum over cells in bispherical-like variables is replaced by a graded grid
    zs=np.concatenate([[-400,-100,-30,-10],np.sort(np.concatenate([z+s*q for s in(-1,1) for q in(.02,.1,.4)]+[z])),[10,30,100,400]])
    zs=np.unique(zs); rs=np.array([0,.02,.06,.15,.4,1,2.5,6,15,40,120,400])
    xg,wg=np.polynomial.legendre.leggauss(12)
    for a0,a1 in zip(zs[:-1],zs[1:]):
        for r0,r1 in zip(rs[:-1],rs[1:]):
            Z=(a0+a1)/2+(a1-a0)/2*xg; R=(r0+r1)/2+(r1-r0)/2*xg
            ZZ,RR=np.meshgrid(Z,R); W=np.outer(wg,wg)*(a1-a0)*(r1-r0)/4
            d=np.sqrt(RR[...,None]**2+(ZZ[...,None]-z)**2); vi=1/(2*d); V=eps+vi.sum(-1)
            gr=-RR[...,None]/(2*d**3); gz=-(ZZ[...,None]-z)/(2*d**3); Gr=gr.sum(-1); Gz=gz.sum(-1)
            ur=(gr*V[...,None]-vi*Gr[...,None])/V[...,None]**2; uz=(gz*V[...,None]-vi*Gz[...,None])/V[...,None]**2
            G+=np.einsum('ab,ab,ab,abi,abj->ij',W,V,RR,ur,ur)+np.einsum('ab,ab,ab,abi,abj->ij',W,V,RR,uz,uz)
    return G*2*(2*np.pi)*(2*np.pi)/(4*np.pi**2)
np.set_printoptions(precision=3,suppress=True)
for k in(2,3):
    z=np.arange(k)*1.0-(k-1)/2
    for eps,name in((1.0,'ALF (multi-Taub-NUT)'),(0.0,'ALE A_%d'%(k-1))):
        G=gram(k,eps,z); ev=np.linalg.eigvalsh(G)
        print('2. k=%d %-22s Gram/(4 pi^2) diag %s off %.3f eigenvalues %s'%(k,name,np.diag(G),G[0,1],ev))
print('   predicted: identity for ALF (k forms); identity - 1/k for ALE (k-1 forms: a_i -> 1/k at infinity, sum_p a(p) = 0)')
# ---------- 3   smallest primitive of the form of Taub-NUT on r<R: th = V^-1(dtau+alpha), norm^2 = int V^-1 V r^2 ... ; Eguchi-Hanson: primitive in r
for R in(10,100,1000,10000):
    VV=lambda r:1+1/r
    n=np.sqrt(16*np.pi**2*quad(lambda r:r**2,0,R)[0])                          # |th|^2 = 1/V, volume V r^2 dr
    al=np.sqrt(16*np.pi**2*quad(lambda r:2*VV(r)**-4*r**-4*VV(r)*r**2,1e-9,R,limit=400)[0])   # |dth|^2 = 2 V^-4 r^-4
    print('3. Taub-NUT R=%6d  N(R)/(R |alpha|) = %.4f'%(R,n/(R*al)))
print('   grows like R^(1/2): the linear primitive of Theorem A does not exist; the harmonic form survives although H^2 = 0')
# ---------- 4   Atiyah-Hitchin, Hitchin's normalisation: (2bc/f) a' = (b-c)^2-a^2 and cyclic, f = -b/rho
def rhs(r,y):
    a,bb,cc,L=y; ff=-bb/r
    return [ff*((bb-cc)**2-a*a)/(2*bb*cc),ff*((cc-a)**2-bb*bb)/(2*cc*a),ff*((a-bb)**2-cc*cc)/(2*a*bb),-ff*a/(bb*cc)]
e=1e-4; s=solve_ivp(rhs,(np.pi+e,40),[2*e,np.pi+e/2,-np.pi+e/2,0],rtol=1e-11,atol=1e-13,dense_output=True)
F=lambda r:np.exp(s.sol(r)[3])
for r in(10,20,30,40): print('4. AH rho=%d  a=%.4f b=%.4f c=%.5f  F_1=%.3e  F_1*exp(rho/2)=%.4f'%(r,*s.sol(r)[:3],F(r),F(r)*np.exp(r/2)))
# phi = d(F_1 sigma_1), a_0 = -F_1 sigma_1(X) (-> 0 at infinity); int phi^phi = F_1^2 int sigma_1 dsigma_1 = 16 pi^2/(order of the group at infinity)
# universal cover: SO(3) orbits divided by Z_2: volume of sigma_123 = 8 pi^2/2
print('   |int phi^phi| = F_1(bolt)^2 vol(SO(3)/Z_2) = %.6f ; 4 pi^2 |a_0|^2 = %.6f'%(F(np.pi+e)**2*4*np.pi**2,4*np.pi**2*F(np.pi+e)**2))
