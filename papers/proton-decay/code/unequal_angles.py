# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# As small_angle.py, for unequal small angles: w0 = (mu3 z^2 - mu1 x^2 - mu2 y^2)/2, mu3 = mu1 + mu2 = 2, full three-dimensional problem (octant x,y,z > 0).
# Tests: 2G against the Gaussian integral; assumption (i): kappa = -phi''/2 largest at 0; theorem: -K_XX <= 2 (K - X K_X)/X^2, both sides decreasing.
# usage: unequal_angles.py mu1 h
import sys, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import cg, LinearOperator
from scipy.special import erfc
from scipy.integrate import quad
from scipy.optimize import fsolve
from scipy.interpolate import CubicSpline
m1, h0 = float(sys.argv[1]), float(sys.argv[2]); m2 = 2-m1; mus = np.array([m1, m2, 2.])
Ln = np.array([max(6.5, 3.2/np.sqrt(m1)), max(6.5, 3.2/np.sqrt(m2)), 6.5]); hs = np.array([h0*max(1, .6/np.sqrt(m1)), h0*max(1, .6/np.sqrt(m2)), h0])
n = np.round(Ln/hs).astype(int); hs = Ln/n; N = n.prod(); vol = hs.prod()
c = [(np.arange(k)+.5)*h for k, h in zip(n, hs)]; gr = np.meshgrid(*c, indexing='ij'); idx = np.arange(N).reshape(n)
w0 = lambda x, y, z: .5*(2*z*z-m1*x*x-m2*y*y); W = w0(*gr).ravel()
fa, fb, fA, fW = [], [], [], []; rob = np.zeros(n)
for k in range(3):
    lo = [slice(None)]*3; hi = [slice(None)]*3; lo[k] = slice(None,-1); hi[k] = slice(1,None); lo, hi = tuple(lo), tuple(hi)
    fa.append(idx[lo].ravel()); fb.append(idx[hi].ravel()); p = [(g[lo]+g[hi])/2 for g in gr]; fW.append(w0(*p).ravel()); fA.append(np.full(fa[-1].size, vol/hs[k]**2))
    e = [slice(None)]*3; e[k] = -1; e = tuple(e); q = [g[e] for g in gr]; q[k] = q[k]+hs[k]/2; rob[e] += vol/hs[k]*Ln[k]/(q[0]**2+q[1]**2+q[2]**2)
a, b, Af, Wf = map(np.concatenate, (fa, fb, fA, fW)); rob = rob.ravel()
cc = idx[:,:,0].ravel(); Ac = np.full(cc.size, vol/hs[2]**2); Wc = w0(gr[0][:,:,0], gr[1][:,:,0], 0.).ravel()
tt = idx[:,:,-1].ravel(); At = np.full(tt.size, vol/hs[2]**2*2); Wt = w0(gr[0][:,:,-1], gr[1][:,:,-1], Ln[2]).ravel()
def asm(u, xi, x):
    l4 = np.log(4); lq = 2*Wf+u[a]+u[b]+x-l4; d = xi[a]-xi[b]; e = .5*(np.exp(.5*lq)*d)**2*Af
    qc = .5*Ac*np.exp(2*Wc+2*u[cc]+x-l4)*4; dc = xi[cc]-1; ec = .5*qc*dc**2; qt = At*np.exp(2*Wt+2*u[tt]+x-l4); et = .5*qt*xi[tt]**2
    B = e.sum()+ec.sum()+et.sum(); U = .5*(Af*(u[a]-u[b])**2).sum()+.5*(rob*u*u).sum(); S = np.exp(-W-u-x/2); add = np.bincount
    du = Af*(u[a]-u[b]); gu = add(a, du+e, N)+add(b, -du+e, N)+add(cc, 2*ec, N)+add(tt, 2*et, N)+rob*u
    gx = add(a, np.exp(lq)*Af*d, N)-add(b, np.exp(lq)*Af*d, N)+add(cc, qc*dc, N)+add(tt, qt*xi[tt], N)
    gux = add(a, e, N)+add(b, e, N)+add(cc, 2*ec, N)+add(tt, 2*et, N); I = np.concatenate; al = np.arange(N)
    qaa, qbb, qab = [np.exp(lq+np.log(Af)+r) for r in (-2*W[a]-2*u[a]-x, -2*W[b]-2*u[b]-x, -W[a]-u[a]-W[b]-u[b]-x)]
    f = np.exp(lq)*Af*d; r = I([a,b,a,b,a,a,b,b,cc,tt,al, a+N,b+N,a+N,b+N,cc+N,tt+N, a,a,b,b,cc,tt])
    k = I([a,b,b,a,a,b,a,b,cc,tt,al, a+N,b+N,b+N,a+N,cc+N,tt+N, a+N,b+N,a+N,b+N,cc+N,tt+N])
    v = I([Af,Af,-Af,-Af,e,e,e,e,4*ec,4*et,rob, qaa,qbb,-qab,-qab,qc*S[cc]**2,qt*S[tt]**2, f*S[a],-f*S[b],f*S[a],-f*S[b],2*qc*dc*S[cc],2*qt*xi[tt]*S[tt]])
    up = sp.csr_matrix((v, (r, k)), (2*N, 2*N)); uu = sp.csr_matrix((v[-(4*a.size+cc.size+tt.size):], (r[-(4*a.size+cc.size+tt.size):], k[-(4*a.size+cc.size+tt.size):])), (2*N, 2*N))
    return 8*B, 8*(U+B), np.r_[gu, gx*S], up+uu.T, np.r_[gux, gx*S], S
def solve(H, g, tol):
    D = 1/H.diagonal(); s, info = cg(H, g, rtol=tol, maxiter=6000, M=LinearOperator(H.shape, matvec=lambda z: D*z)); return s
pred = 4*(4*np.pi)**-1.5*quad(lambda T: 2*T/np.sqrt(np.prod(T*T+1/(2*mus))), 0, np.inf)[0]
def t12(A):                                                # Lawlor neck for small angles, t_i = 2 mu_i
    Q = lambda y: np.sqrt((1+A[0]*y*y)*(1+A[1]*y*y)); return [2/np.pi*quad(lambda s: A[i]*np.cosh(s)/((1+A[i]*np.sinh(s)**2)*Q(np.sinh(s))), 0, 40, limit=300)[0] for i in (0,1)]
A = np.exp(fsolve(lambda v: np.log(np.array(t12(np.exp(v)))/(2*mus[:2])), np.log(4*(2*mus[:2])**2*[1,1]/1.), xtol=1e-11))
x0 = quad(lambda s: np.cosh(s)/np.sqrt((1+A[0]*np.sinh(s)**2)*(1+A[1]*np.sinh(s)**2)), 0, 40, limit=300)[0]/np.pi; m0 = 2/3/np.sqrt(A[0]*A[1]); BL = 1.5*m0**(2/3)/x0
u = np.zeros(N); xi = erfc(np.sqrt(2.)*gr[2].ravel()); res = []
for x in np.arange(-5, 9.01, .5):
    for it in range(30):
        m, K, g, H, gx, S = asm(u, xi, x); s = -solve(H, g, 1e-4 if it < 3 else 1e-7); st = min(1., 1.2/abs(s[:N]).max()); u = u+st*s[:N]; xi = xi+st*s[N:]*S
        if abs(s[:N]).max() < 1e-7: break
    m, K, g, H, gx, S = asm(u, xi, x); ph = m-8*np.dot(gx, solve(H, gx, 1e-9)); res.append((x, m, ph, K))
x, m, ph, K = np.array(res).T; y = (m-ph)/m**2; cs = CubicSpline(np.log(m), y); ka = y+1.5*cs(np.log(m),1)+.5*cs(np.log(m),2)
X0 = (1-np.sqrt(1-4*pred*m[0]))/(2*pred); X = X0*np.exp(x-x[0]); l = (m-ph)/X**2; rr = 2*(K-m)/X**2
print("mu = (%.2f, %.2f, 2), grid %s ; 2G expected %.5f ; Lawlor form phi = %.4f m^(1/3)" % (m1, m2, tuple(int(k) for k in n), pred, BL))
print("    X          m          phi       kappa/2G   -K_XX/2G   2(K-XK_X)/X^2/2G   phi/Lawlor")
for j in range(0, len(x), 2): print("  %9.4g %9.5f  %9.5f   %8.4f   %8.5f   %8.5f   %8.4f" % (X[j], m[j], ph[j], ka[j]/pred, l[j]/pred, rr[j]/pred, ph[j]/(BL*m[j]**(1/3))))
print("kappa decreasing: %s ; -K_XX decreasing: %s ; 2(K-XK_X)/X^2 decreasing: %s ; inequality -K_XX <= 2(K-XK_X)/X^2 holds: %s ; large-m bound (i): %.3f of 2G, (i'): %.3f" % (
    bool((np.diff(ka[1:-1]) < 0).all()), bool((np.diff(l) < 0).all()), bool((np.diff(rr) < 0).all()), bool((l <= rr).all()),
    max((M-BL*M**(1/3))/M**2 for M in np.linspace(.1,60,20000))/pred, max((1-q)/(M*(2-q)**2) for M in np.linspace(.1,60,20000) for q in [BL*M**(-2/3)] if q < 1)/pred))
