# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# The part of K1 linear in u (one-loop source of the Higgs field), computed in position space for q = 1 (axial symmetry), and the sum S.
#  1. fixed t: H_lin(t) from the direct chain (1-forms minus three times 0-forms) against t d/dt of -4 int G_t u (triplet), -1 int G_t u (doublet);
#     G_t = normalised Gaussian prod sqrt(g_i/pi) exp(-g_i x_i^2), g_i = kappa_i tanh(kappa_i t)
#  2. tau = int dt/t^2 int d^3x sigma_t (J2/k2 + 2 J1/k1), sigma_t = potential of G_t, J1 = omega^2, J2 = 2 u1 omega^2 + 2 d_z(omega c), total charge 0;
#     grid in (r,z), u1 from its own ordinary integral, c from the differential equation (sparse solve), not from the Gaussian formula
#  3. S for the 10, for one charged field, for the 5; relative correction = -(g7^2/2)/(32 pi^2) mu^(3/2) S' with g7^2/2 = (2 pi)^4/M11^3
import sys; sys.argv = [sys.argv[0]]+(sys.argv[1:] or ['1'])
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import splu
import direct as D
KA, NZ = D.KA, D.NZ
g = (.8,.8,1.3); one = np.array([1.])
def Hlin(r, t): return sum(m*float(D.chain(R, [lambda R,a,b: D.uvert(R,a,b,one,tuple(x*one for x in g))], [np.array([t])])[0])*(-t) for R,m in D.REPS[r])
def Slin(t): G = KA*np.tanh(KA*t); return -np.prod(np.sqrt(G/(G+np.array(g))))
for r, n in ((2,1),(3,4)):
    for t in (.05,.5,3.): d = 1e-3*t; x = n*t*(8*(Slin(t+d)-Slin(t-d))-(Slin(t+2*d)-Slin(t-2*d)))/(12*d); print("1  R = %d t = %.2f  direct %+.9f   t dS/dt %+.9f" % (r, t, Hlin(r,t), x))
k1 = .5*NZ**2*np.prod(np.sqrt(np.pi/KA))
def run(nr, nz, R=7., Z=5.5):
    hr, hz = R/nr, Z/nz; r = (np.arange(nr)+.5)*hr; z = (np.arange(nz)+.5)*hz; rr, zz = np.meshgrid(r, z, indexing='ij')
    s, w = D.half(.2); u1 = np.zeros_like(rr); uz = np.zeros_like(rr)
    for a,b in zip(s,w): c, gg = D.u1par(a); e = b*c*np.exp(-gg[0]*rr**2-gg[2]*zz**2); u1 += e; uz += -2*gg[2]*zz*e
    om = NZ*np.exp(-rr**2/2-zz**2)
    # c odd in z: (-lap + r^2 + 4 z^2) c = 2 omega d_z u1, second order differences, Dirichlet at z = 0 (ghost -c), at R, Z
    N = nr*nz; I = np.arange(N).reshape(nr,nz); rows=[]; cols=[]; vals=[]; dia = (rr**2+4*zz**2).copy()
    for i in range(nr):
        rp = (i+1)*hr; rm = i*hr
        if i < nr-1: rows.append(I[i]); cols.append(I[i+1]); vals.append(np.full(nz,-rp/(r[i]*hr**2)))
        if i > 0: rows.append(I[i]); cols.append(I[i-1]); vals.append(np.full(nz,-rm/(r[i]*hr**2)))
        dia[i] += (rp+rm)/(r[i]*hr**2)
    rows += [I[:,:-1].ravel(), I[:,1:].ravel()]; cols += [I[:,1:].ravel(), I[:,:-1].ravel()]; vals += [np.full(nr*(nz-1),-1/hz**2)]*2; dia += 2/hz**2; dia[:,0] += 1/hz**2
    M = sp.csc_matrix((np.concatenate(vals+[dia.ravel()]), (np.concatenate(rows+[I.ravel()]), np.concatenate(cols+[I.ravel()]))), (N,N)); c = splu(M).solve((2*om*uz).ravel()).reshape(nr,nz)
    dV = 2*2*np.pi*rr*hr*hz; J1 = om**2; k2 = -np.sum(dV*2*u1*J1)/4                                             # int J2 = -4 k2
    # sigma_t and its z derivative: int ds over Gaussians;  sum over t first
    t, wt = D.half(.25, -14., 14.); sg, wsg = D.half(.25, -12., 20.); Sig = np.zeros_like(rr); dSig = np.zeros_like(rr)
    for tt, ww in zip(t, wt):
        G = KA*np.tanh(KA*tt); v = 1/(4*G)
        # substitution s -> s*(scale) for convergence: scale = v[0]
        s = sg*v[0]; p = wsg*v[0]/(4*np.pi)**1.5/((s+v[0])*np.sqrt(s+v[2]))*ww/tt**2
        A = 1/(4*(s+v[0])); B = 1/(4*(s+v[2]))
        E = np.expm1(-np.multiply.outer(rr**2, A)-np.multiply.outer(zz**2, B)); Sig += E@p; dSig += ((E+1)@(p*-2*B))*zz
    T1 = np.sum(dV*Sig*J1); T2 = np.sum(dV*(2*u1*J1*Sig-2*om*c*dSig)); return k2, T2/k2+2*T1/k1, np.sum(dV*J1)/2
if __name__ == '__main__':
    v = []
    for n in (60, 120, 240): k2, tau, k = run(n, n); v.append((k2,tau)); print("2  grid %d: k1 = %.7f (exact %.7f), k2 = %.7f (sqrt(pi)/8 = %.7f), tau = %.7f" % (n, k, k1, k2, np.sqrt(np.pi)/8, tau), flush=True)
    a = np.array(v); e1 = (4*a[1:]-a[:-1])/3; e2 = (16*e1[1]-e1[0])/15; tau = e2[1]; print("   extrapolated: k2 = %.7f, tau = %.7f" % tuple(e2)); k2 = np.sqrt(np.pi)/8
    A2, B2, B3 = .2265816, -.1001739, -.5533894                                                                   # direct_q1.out, finest run
    for name, b, a in (("10 of SU(5)", B3-20*B2, 16), ("one charged field", -B3, 4), ("5 of SU(5)", -B3-8*B2, 12)):
        S = b/k2-2*a*A2/k1-a*tau; print("3  %-18s S = %.4f   C = (sqrt(pi)/2) z (1 - %.4f z^3)" % (name, S, np.pi**2/2*S))
