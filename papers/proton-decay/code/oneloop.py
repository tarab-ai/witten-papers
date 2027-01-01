# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# One-loop Kaehler potential of 7d super Yang-Mills on the localised chiral field, K1_R(X) = a_R X + b_R X^2 (units mu_H = 1), R = 2 (charges 1,0), 3.
#   K1_R = -(1/32 pi^2) int dt/t^2 H_R(t),  H_R = sum_p (-1)^p p Tr_p exp(-t Delta_p)   (torsion combination);
#   d K1_R = -(1/32 pi^2) int dt/t^2 Tr (-1)^F alpha exp(-t Delta),  alpha = h^-1 dh the change of the metric of the flat bundle.
# usage: oneloop.py h      (step of the quadrature)
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from multiprocessing import Pool
from engine import *
C0 = -1/(32*np.pi**2)
EPS = .08*4.**-np.arange(6)                          # smooth cutoff exp(-eps/t); the limit eps -> 0 is taken by Richardson in powers of sqrt(eps)
def limit(v):
    v = np.array(v)
    for k in range(1, v.shape[1]): v = (2.**k*v[:,1:]-v[:,:-1])/(2.**k-1)
    return v[:,0]
def split(fun, nd, h):
    """sum over the grid in slabs of the first variable"""
    s, w = nodes(h); return [(fun, nd, h, i) for i in range(len(s))]
def slab(job):
    fun, nd, h, i = job[:4]; s, w = nodes(h)
    S, Wt = grid(nd-1, h) if nd > 1 else ([], np.array([1.])); m = len(Wt); S = [np.full(m, s[i])]+list(S); Wt = Wt*w[i]
    tot = np.zeros((2,len(EPS))); nt = dict(C2=3, C4=2, C3=2).get(fun, nd)   # number of heat-kernel times among the variables
    for k in range(0, m, 20000):
        sl = slice(k, k+20000); v = [x[sl] for x in S]; t = sum(v[:nt]); ok = t > EPS[-1]/40
        if not ok.any(): continue
        v = [x[ok] for x in v]; cut = np.exp(-EPS[None,:]/t[ok][:,None]); w1 = Wt[sl][ok]
        for r,f in enumerate(globals()[fun](*v)):
            assert np.isfinite(f).all(); tot[r] += (w1*f)@cut
    return tot
# every function returns the integrands for (rep 2, rep 3)
def A1(s1, s2):                                       # alpha = T3, two vertices
    out = []
    for rep in (2, 3):
        r = 0
        for c1 in charges(rep):
            if T3(rep,c1) == 0: continue
            for c2 in neigh(rep,c1): r = r+T3(rep,c1)*chain([Vsite(rep,c1,c2), Vsite(rep,c2,c1)], [Prop(c2,s2), Prop(c1,s1)], 2)
        out.append(r/(s1+s2)**2)
    return out
def C1(s1, s2, s3, s4):                               # alpha = T3, four vertices
    t = s1+s2+s3+s4; out = []
    for rep in (2, 3):
        r = 0
        for c1 in ((1,0) if rep == 2 else (1,)):      # rep 3: charge -1 gives the same as +1
            for c2 in neigh(rep,c1):
                for c3 in neigh(rep,c2):
                    for c4 in neigh(rep,c3):
                        if abs(c4-c1) != 1: continue
                        V = [Vsite(rep,c1,c2), Vsite(rep,c2,c3), Vsite(rep,c3,c4), Vsite(rep,c4,c1)]; f = T3(rep,c1)*(2 if rep == 3 else 1)
                        for nums, wt in (('DDD', 2/t**3), ('QQD', 1/t**2), ('QDQ', 1/t**2), ('DQQ', 1/t**2)):
                            r = r+f*wt*chain(V, [Prop(c2,s2,nums[0]), Prop(c3,s3,nums[1]), Prop(c4,s4,nums[2]), Prop(c1,s1)], 4)
        out.append(r)
    return out
def C2(s1, s2, s3, su):                               # alpha = 2 T3 u1, two vertices
    t = s1+s2+s3; g, U = ucomp(su); out = []
    for rep in (2, 3):
        r = 0
        for c1 in ((1,0) if rep == 2 else (1,)):
            for c2 in neigh(rep,c1):
                sit = [Site(g,ONE,U), Vsite(rep,c1,c2), Vsite(rep,c2,c1)]; f = 2*T3(rep,c1)*(2 if rep == 3 else 1)
                for nums, wt in (('DDD', 2/t**3), ('QQD', 1/t**2), ('QDQ', 1/t**2), ('DQQ', 1/t**2)):
                    r = r+f*wt*chain(sit, [Prop(c1,s1,nums[0]), Prop(c2,s2,nums[1]), Prop(c1,s3,nums[2])], 2)
        out.append(r)
    return out
def C3(s1, s2, su, sv):                               # alpha = 2 T3 u1, vertex -T3 grad u1
    t = s1+s2; g, U = ucomp(su); g2, U2 = ucomp(sv)
    V = Site(g2, None, U2, [(i, PSI[i]+BAR[i], 2*g2[i]) for i in range(3)])
    r = sum(chain([Site(g,ONE,U), V], [Prop(1,s1,n[0]), Prop(1,s2,n[1])], 1) for n in ('QD','DQ'))/t**2
    return [2*.25*r, 2*2*r]                           # sum of 2 T3^2 over the charged states
def ctilde(tau, su):
    """c = int dtau dsu  coef * z exp(-sum g_i x_i^2):  H_+ c = -2 Q^dagger (u1 omega) = 2 omega d_z u1"""
    g, U = ucomp(su); co = 2*(-2*g[2])*U*NZ*np.exp(-2*W2[2]*tau); out = []
    for i in range(3):
        P, al, be = kernel(1, tau, i); d = al+2*(g[i]+GOM[i]); co = co*P*np.sqrt(2*np.pi/d); out.append(.5*(al-be**2/d))
        if i == 2: co = co*be/d
    return tuple(out), co
def C4(s1, s2, tau, su):                              # alpha = c (T_+ + T_-), one vertex
    t = s1+s2; g, co = ctilde(tau, su); out = []
    for rep in (2, 3):
        r = 0; f = 1. if rep == 2 else np.sqrt(2.)
        for c1 in charges(rep):
            for c2 in neigh(rep,c1):
                for nums in ('QD','DQ'): r = r+f/t**2*chain([Site(g,None,co,[(2,ONE,1.)]), Vsite(rep,c2,c1)], [Prop(c2,s1,nums[0]), Prop(c1,s2,nums[1])], 1)
        out.append(r)
    return out
def tadpole(h):
    """tau = int dt/t^2 int d^3x j_+ (u2/K2 + 2 u1/K1);  j_+ = -(normalised Gaussian exp(-sum kappa_i tanh(kappa_i t) x_i^2)), (-grad^2)(...) = rho, total charge 0.
    Averages of potentials of Gaussians are averages over the sphere (engine.potential); charge 0 is used to subtract the source of u1."""
    t, wt = nodes(h); gj = [.25/(abs(k)*np.tanh(abs(k)*t)) for k in W2]; tot = np.zeros(len(t))
    (s,), w = grid(1, h); g, U = ucomp(s); P = [2*a+b for a,b in zip(GOM,g)]; ch = -2*U*NZ**2*np.prod([np.sqrt(np.pi/p) for p in P], axis=0)/K2
    (tau,su), w2 = grid(2, h); ok = np.exp(-2*W2[2]*tau) > 1e-20; tau, su, w2 = tau[ok], su[ok], w2[ok]
    g2, C = ctilde(tau, su); P2 = [a+b for a,b in zip(GOM,g2)]; ch2 = -2*NZ*C*np.prod([np.sqrt(np.pi/p) for p in P2], axis=0)/K2/(2*P2[2])
    for n in range(len(t)):
        Y = sum((gj[i][n]+1/(8*GOM[i]))*SPH[i] for i in range(3))[None]; X = np.stack([gj[i][n]+.25/P[i] for i in range(3)], -1)@SPH
        tot[n] = np.sum(w*ch*(((Y-X)/(np.sqrt(X)*np.sqrt(Y)*(np.sqrt(X)+np.sqrt(Y))))@SPW))                 # X^(-1/2) - Y^(-1/2) without cancellation
        X2 = np.stack([gj[i][n]+.25/P2[i] for i in range(3)], -1)@SPH; tot[n] += np.sum(w2*ch2*((.5*SPH[2]*X2**-1.5)@SPW))
    return -np.sum(wt*tot/t**2)/(4*np.pi**1.5), np.sum(w*ch)
def total(pool, fun, nd, h): return sum(pool.map(slab, split(fun, nd, h), chunksize=1))
def combine(a1, bp, tau):
    """S: canonical coupling = tree * (1 - (pi^2/2) z^3 S), z = sqrt(mu)/M11, mu = first gradient; a1 = a_2, bp = (b_2, b_3) without tadpole"""
    return dict(SO10_c1 = (bp[1]-20*bp[0])/K2-32*a1/K1-16*tau, SU2 = -bp[1]/K2-8*a1/K1-4*tau, SU6_5 = -(bp[1]+8*bp[0])/K2-24*a1/K1-12*tau)
if __name__ == '__main__':
    hh = [float(x) for x in sys.argv[1:]]; lead = np.sqrt(np.pi)/2*(K2/K1**2)*4*np.sqrt(np.pi)
    print("gradients (1, %.3f, -%.3f):  K1 = %.7f  K2 = %.7f  C = %.6f z (1 - (pi^2/2) S z^3)" % (GQ, 1+GQ, K1, K2, lead))
    with Pool(10) as pool:
        for h in (1., .7, .5):
            v1 = limit(total(pool, 'A1', 2, h)); print("h = %.3f  a_R/C0 without tadpole (R = 2, 3): %s, ratio %.9f" % (h, v1, v1[1]/v1[0]), flush=True)
        a1 = v1[0]
        for h in (1., .5): tau, q4 = tadpole(h); print("h = %.3f  tadpole tau = %.7f, charge (exactly 4) %.6f" % (h, tau, q4), flush=True)
        for h in hh:
            c = [limit(total(pool, f, 4, h)) for f in ('C1','C2','C3','C4')]; bp = .5*c[0]+c[1]+.5*c[2]+c[3]
            print("h = %.3f  C1 %s C2 %s C3 %s C4 %s" % (h, *c)); print("           b_R/C0 without tadpole %s" % bp); S = combine(a1, bp, tau)
            for k,v in S.items(): print("           %-8s S = %.5f   relative correction -%.4f z^3   C_root = lead (3 pi^2 S/2)^(-1/3) = %.4f" % (k, v, np.pi**2/2*v, lead*(1.5*np.pi**2*v)**(-1/3)), flush=True)
