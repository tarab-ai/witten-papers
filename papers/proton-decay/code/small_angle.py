# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# Small brane angles: 7d U(2) Yang-Mills with Higgs field (mu_H x, mu_H y, -2 mu_H z), one chiral field at the origin (I-257-1).
# The whole function K(|Phi|^2) is computed: for flat complexified fields the D-term equation is a harmonic map R^3 -> H^2
# with metric dw^2 + e^(2w) dX^2, w -> w0 = mu_H (2 z^2 - r^2)/2, X(z -> +-infinity) = +-Phi/2.  Units mu_H = 1.
#   K = E/g^2, E = (1/2) int |grad(w-w0)|^2 + e^(2w)|grad X|^2 ;  m = g^2 K'(x) = (1/2) int e^(2w)|grad X|^2, x = ln|Phi|^2 ; phi = dm/dx
# Expected: phi = m - 2G m^2, 2G = 1/(2 sqrt(pi)) (string theory and perturbation theory); phi -> 1.4423 m^(1/3) (Lawlor neck).
# Question: is the curvature -phi''/2 largest at m = 0?
import sys, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import splu
h, R, Z = float(sys.argv[1]), 9., 8.
nr, nz = int(round(R/h)), int(round(Z/h)); N = nr*nz
r = (np.arange(nr)+.5)*h; z = (np.arange(nz)+.5)*h
idx = np.arange(N).reshape(nr, nz); w0 = lambda r, z: z*z-r*r/2
# faces: a, b (nodes), area/h, w0 on the face
a1 = idx[:-1,:].ravel(); b1 = idx[1:,:].ravel(); rf = (np.arange(1,nr)*h)[:,None]*np.ones(nz); A1 = (2*np.pi*rf*h/h).ravel(); W1 = w0(rf, z[None,:]).ravel()
a2 = idx[:,:-1].ravel(); b2 = idx[:,1:].ravel(); rr = r[:,None]*np.ones(nz-1); A2 = (2*np.pi*rr*h/h).ravel(); W2 = w0(rr, (np.arange(1,nz)*h)[None,:]).ravel()
a = np.r_[a1,a2]; b = np.r_[b1,b2]; Af = np.r_[A1,A2]; Wf = np.r_[W1,W2]
c = idx[:,0]; Ac = 2*np.pi*r; Wc = w0(r, 0.)                      # symmetry plane z = 0, xi = 1 there
t = idx[:,-1]; At = 2*np.pi*r*h; Wt = w0(r, Z)                    # top: xi = 0 (half a cell away)
# Robin condition u ~ 1/distance at r = R and z = Z
rob = np.zeros(N); rob[idx[-1,:]] += 2*np.pi*R*h*R/(R*R+z*z); rob[idx[:,-1]] += 2*np.pi*r*h*Z/(r*r+Z*Z)
W = w0(r[:,None], z[None,:]).ravel()
def assemble(u, xi, x, want):
    lq = Wf*2+u[a]+u[b]+x-np.log(4)
    d = xi[a]-xi[b]; sq = np.exp(.5*lq)*np.sqrt(Af); e = .5*(sq*d)**2       # energy per face
    qc = .5*Ac*np.exp(2*Wc+2*u[c]+x-np.log(4))*4; dc = xi[c]-1; ec = .5*qc*dc**2
    qt = At/(h/2)*np.exp(2*Wt+2*u[t]+x-np.log(4)); et = .5*qt*xi[t]**2
    m = 2*(e.sum()+ec.sum()+et.sum())                                         # both halves
    if not want: return m
    du = Af*(u[a]-u[b])
    gu = np.zeros(N); np.add.at(gu, a, du+e); np.add.at(gu, b, -du+e); gu[c] += 2*ec; gu[t] += 2*et; gu += rob*u
    S = np.exp(-W-u-x/2)                                                      # scaling of xi
    q = sq*sq; qd = np.exp(lq)*Af*d
    gx = np.zeros(N); np.add.at(gx, a, qd); np.add.at(gx, b, -qd); gx[c] += qc*dc; gx[t] += qt*xi[t]
    I = lambda *v: np.concatenate(v)
    rows = I(a,b,a,b, a,a,b,b, c, t, np.arange(N)); cols = I(a,b,b,a, a,b,a,b, c, t, np.arange(N))
    vals = I(Af,Af,-Af,-Af, e,e,e,e, 4*ec, 4*et, rob); Huu = sp.csc_matrix((vals,(rows,cols)),(N,N))
    Hxx = sp.csc_matrix((I(q*S[a]**2,q*S[b]**2,-q*S[a]*S[b],-q*S[a]*S[b],qc*S[c]**2,qt*S[t]**2),(I(a,b,a,b,c,t),I(a,b,b,a,c,t))),(N,N))
    Hux = sp.csc_matrix((I(qd*S[a],-qd*S[b],qd*S[a],-qd*S[b],2*qc*dc*S[c],2*qt*xi[t]*S[t]),(I(a,a,b,b,c,t),I(a,b,a,b,c,t))),(N,N))
    # derivative of the gradient with respect to x: the xi-part of the energy is proportional to e^x
    gux = np.zeros(N); np.add.at(gux, a, e); np.add.at(gux, b, e); gux[c] += 2*ec; gux[t] += 2*et
    return m, np.r_[gu, gx*S], sp.bmat([[Huu,Hux],[Hux.T,Hxx]], format='csc'), np.r_[gux, gx*S], S
from scipy.special import erf
zz = (np.ones((nr,1))*z[None,:]).ravel()
from scipy.special import erfc
u = np.zeros(N); xi = erfc(np.sqrt(2.)*zz)                        # linear zero mode: X' ~ exp(-2 z^2)
res = []
xs = np.concatenate([np.arange(-6, 2, .5), np.arange(2, 14.01, .25)])
for x in xs:
    for it in range(40):
        m, g, H, gx, S = assemble(u, xi, x, True); lu = splu(H, permc_spec='MMD_AT_PLUS_A', options=dict(SymmetricMode=True), diag_pivot_thresh=.01)
        s = -lu.solve(g); st = min(1., 1.5/abs(s[:N]).max()); u = u+st*s[:N]; xi = xi+st*s[N:]*S
        if abs(s[:N]).max() < 1e-9: break
    m, g, H, gx, S = assemble(u, xi, x, True); s = -splu(H, permc_spec='MMD_AT_PLUS_A', options=dict(SymmetricMode=True), diag_pivot_thresh=.01).solve(gx)
    # dm/dx = m + grad_u,xi m . s ; m = 2*(xi-energy), gradient of the xi-energy = (gux, gx)
    phi = m+2*np.dot(gx, s); res.append((x, m, phi, it, -u.min()))
res = np.array(res); m, ph = res[:,1], res[:,2]
print("h = %.3f, nodes %d" % (h, N)); print("    x        m         phi      (m-phi)/m^2 [2G if constant]   phi/(1.4423 m^(1/3))   largest |w-w0|")
for q in res[::3]: print("  %5.2f  %9.5f  %9.5f   %9.5f   %9.5f   %7.3f" % (q[0], q[1], q[2], (q[1]-q[2])/q[1]**2, q[2]/(1.4423*q[1]**(1/3)), q[4]))
from scipy.interpolate import CubicSpline
# y = (m-phi)/m^2 as a function of ln m; curvature -phi''/2 = y + (3/2) y_t + (1/2) y_tt
y = (m-ph)/m**2; cs = CubicSpline(np.log(m), y); k = y+1.5*cs(np.log(m),1)+.5*cs(np.log(m),2)
print("curvature -phi''/2 (expected at m = 0: 1/(2 sqrt(pi)) = %.5f):" % (1/(2*np.pi**.5)))
for j in range(1, len(k)-1, 4): print("  m = %9.5f   curvature = %.5f" % (m[j], k[j]))
print("largest (m-phi)/m^2: %.5f at m = %.4f ; curvature decreasing on the whole computed range: %s ; (m-phi)/m^2 decreasing: %s" % (y.max(), m[y.argmax()], bool((np.diff(k[1:-1]) < 0).all()), bool((np.diff(y) < 0).all())))
j = np.argmin(abs(m-3.727)); print("bound used in moduli_metric.py, phi replaced by its large-m form: max (m-1.4423 m^(1/3))/m^2 = %.5f = %.3f of 2G" % (max((m-1.4423*m**(1/3))/m**2), max((m-1.4423*m**(1/3))/m**2)*2*np.pi**.5))
