# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# Closed chains of heat kernels for the supersymmetric quantum mechanics on R^3 with charged states in the Higgs field grad w0,
# w0 = ((1+q) z^2 - x^2 - q y^2)/2, gradients (1, q, -(1+q)) in units of the first; q = environment variable GRADQ, default 1.   Q = sum psi^i (d_i - q d_i w0),  QQ = Q + Q^dagger (hermitian), Delta = QQ^2.
# Each direction i: charge c, kappa = |c| (1,q,1+q); Delta_i = p^2 + kappa^2 x^2 + q w0_i'' (empty) or - q w0_i'' (filled).
import os, numpy as np
GQ = float(os.environ.get('GRADQ', 1)); W2 = (-1., -GQ, 1.+GQ)                                   # second derivatives of w0
a = np.array([[0.,0.],[1.,0.]]); Zz = np.diag([1.,-1.]); I2 = np.eye(2)   # a = creation (wedge dx), state 0 empty, 1 filled
def k3(A,B,C): return np.kron(np.kron(A,B),C)
PSI = [k3(a,I2,I2), k3(Zz,a,I2), k3(Zz,Zz,a)]; BAR = [p.T for p in PSI]
GAM = k3(Zz,Zz,Zz)                                    # (-1)^F
OCC = np.array([[(n>>(2-i))&1 for i in range(3)] for n in range(8)])      # occupation numbers
ONE = np.eye(8)
def kernel(q, s, i):
    """(pref, alpha, beta): K(x,x') = pref exp(-alpha(x^2+x'^2)/2 + beta x x'), e^(-kappa s) of the ground state taken out"""
    if q == 0: return 1/np.sqrt(4*np.pi*s), 1/(2*s), 1/(2*s)
    k = abs(W2[i]); e = np.exp(-4*k*s); d = -np.expm1(-4*k*s)
    return np.sqrt(k/np.pi/d), k*(1+e)/d, 2*k*np.exp(-2*k*s)/d
def energies(q):                                      # remaining energy of the 8 fermion states, ground state of the oscillators
    E = np.zeros(8)
    if q:
        for i in range(3): E += abs(W2[i]) + q*W2[i]*(1-2*OCC[:,i])
    return E
class Site:
    """Gaussian exp(-g[i] x_i^2) times coefficient times constant matrix, or times sum_dir mats[dir]*lin[dir]*x_dir"""
    def __init__(s, g, mat=ONE, coef=1., lin=None): s.g, s.mat, s.coef, s.lin = g, mat, coef, lin
class Prop:
    """charge q, time s, num = 'D' (1), 'Q' (QQ acting on the left end)"""
    def __init__(p, q, s, num='D'): p.q, p.s, p.num = q, s, num
def chain(sites, props, nV):
    """Str-type trace  tr[ site0 prop0 site1 prop1 ... prop_last (-1)^F ], bosonic Gaussian integral done exactly.
    Factor (-i)^(nV + number of QQ) included (nV = number of perturbation vertices, each -i times the site)."""
    N = len(sites); n = len(props[0].s); nQ = sum(p.num == 'Q' for p in props)
    assert (nV+nQ) % 2 == 0; sign = (-1.)**((nV+nQ)//2)
    pref = np.ones(n)*sign; C = []; ab = []
    for i in range(3):
        A = np.zeros((n,N,N)); row = []
        for j,p in enumerate(props):
            P, al, be = kernel(p.q, p.s, i); pref = pref*P; row.append((al,be)); l = (j+1) % N
            A[:,j,j] += al; A[:,l,l] += al; A[:,j,l] -= be; A[:,l,j] -= be
        for j,st in enumerate(sites): A[:,j,j] += 2*st.g[i]
        pref = pref*(2*np.pi)**(N/2)/np.sqrt(np.linalg.det(A)); C.append(np.linalg.inv(A)); ab.append(row)
    for st in sites: pref = pref*st.coef
    expo = [np.exp(-p.s[:,None]*energies(p.q)[None,:]) for p in props]
    # list of linear factors: (position in the string, [(dir, matrix, coefficient vector over sites)])
    lin = []
    for j in range(N):
        if sites[j].lin is not None: lin.append((('s',j), [(i, m, {j: c}) for (i,m,c) in sites[j].lin]))
        if props[j].num == 'Q':
            q = props[j].q; l = (j+1) % N; L = []
            for i in range(3):
                al, be = ab[i][j]; L.append((i, PSI[i]-BAR[i], {j: -al, l: be} if l != j else {j: be-al}))
                if q: L.append((i, PSI[i]+BAR[i], {j: -q*W2[i]}))
            lin.append((('p',j), L))
    def string(sub):
        M = None
        for j in range(N):
            m = sub.get(('s',j), sites[j].mat); M = np.broadcast_to(m,(n,8,8)) if M is None else M@m
            if ('p',j) in sub: M = M@sub[('p',j)]
            M = M*expo[j][:,None,:]
        return np.einsum('nii,i->n', M, np.diag(GAM))
    if not lin: return pref*string({})
    assert len(lin) == 2; tot = 0
    (k1,L1),(k2,L2) = lin
    for (i,m1,c1) in L1:
        for (j,m2,c2) in L2:
            if i != j: continue
            w = 0
            for s1,v1 in c1.items():
                for s2,v2 in c2.items(): w = w+v1*v2*C[i][:,s1,s2]
            tot = tot+w*string({k1:m1, k2:m2})
    return pref*tot
# quadrature on (0,infinity): log s = y + .004 y^3, trapezoid in y (exponential convergence in the step)
def nodes(h, lo=-12., hi=14.):
    y = np.arange(np.ceil(lo/h), np.floor(hi/h)+1)*h; s = np.exp(y+.004*y**3); return s, h*s*(1+.012*y*y)
def grid(nd, h):
    s, w = nodes(h); S = np.meshgrid(*[s]*nd, indexing='ij'); Wt = np.meshgrid(*[w]*nd, indexing='ij')
    return [x.ravel() for x in S], np.prod([x.ravel() for x in Wt], axis=0)
NZ = np.sqrt((1+GQ)/np.pi); GOM = (.5, GQ/2, (1+GQ)/2)   # omega = NZ exp(-sum GOM_i x_i^2), the zero mode (coefficient of dz)
def T3(rep, q): return q-.5 if rep == 2 else float(q)
def neigh(rep, q): return [x for x in ((1,0) if rep == 2 else (1,0,-1)) if abs(x-q) == 1]
def charges(rep): return (1,0) if rep == 2 else (1,0,-1)
def Vsite(rep, qL, qR):                               # vertex QQ_1 = -omega (psi^z T_+ + bar psi^z T_-)
    f = 1. if rep == 2 else np.sqrt(2.); return Site(GOM, PSI[2] if qL == qR+1 else BAR[2], -NZ*f)
def ucomp(s):                                         # u1 = int ds U exp(-sum g_i x_i^2)   (times X);  -grad^2 u1 = -omega^2
    f = [1+8*a*s for a in GOM]; return tuple(2*a/b for a,b in zip(GOM,f)), -NZ**2/np.sqrt(f[0]*f[1]*f[2])
K1 = .5*NZ**2*np.prod([np.sqrt(np.pi/(2*a)) for a in GOM])                    # K_tree = (K1 X - K2 X^2)/g^2
def _sphere(n=60):
    x, w = np.polynomial.legendre.leggauss(n); c = (x+1)/2; p = np.pi/4*(x+1); C, P = np.meshgrid(c,p); W = np.outer(w/2, w/2).ravel()
    return np.stack([((1-C*C)*np.cos(P)**2).ravel(), ((1-C*C)*np.sin(P)**2).ravel(), (C*C).ravel()]), W      # averages of n_i^2 over the sphere
SPH, SPW = _sphere()
def potential(a):                                     # int d^3k/(2pi)^3 k^-2 exp(-sum a_i k_i^2) = average over n of (sum a_i n_i^2)^(-1/2) / (4 pi^(3/2))
    return ((np.stack(a, -1)@SPH)**-.5)@SPW/(4*np.pi**1.5)
_s = tuple(np.array([1/(8*a)+1/(8*a)]) for a in GOM); K2 = float(2*.25*(2*K1)**2*potential(_s)[0])           # K2 = 2 D, D = (1/4) int omega^2 (-grad^2)^-1 omega^2
