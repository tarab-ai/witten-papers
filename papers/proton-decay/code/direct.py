# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# Independent computation of the one-loop Kaehler potential K1_R(X) = C0 (A_R X + B_R X^2), C0 = -1/(32 pi^2), R = 2, 3.  Uses nothing from ../tip.
# Route: by the duality of p- and (3-p)-forms  H(t) = Tr exp(-t D1) - 3 Tr exp(-t D0)  on 1-forms and 0-forms (H = coexact 1-forms minus twice 0-forms),
#   D0 = A_i^+ A_i,  (D1)_kl = delta_kl A_i^+ A_i + [A_k, A_l^+],   A_i = d_i - Q w_i - T3 d_i u + beta_i T_+      (w_i = d_i w0, Q = charge, T3 = weight of SU(2))
# w0 = ((1+q) z^2 - x^2 - q y^2)/2;  beta = X^(1/2) omega e_z + X^(3/2) (u1 omega e_z + (d - w') c),  u = X u1 + X^2 u2.
# Direct fourth-order (Duhamel) expansion of exp(-t D): no variation formula, no fermion matrices, traces at fixed t on the simplex s_1+...+s_n = t.
# Each term is a product over the directions of Gaussian moments (Isserlis).  The term linear in u (tadpole) is treated in tadpole.py.
# usage: direct.py q hsimplex hlogt
import sys, itertools, numpy as np
from multiprocessing import Pool
GQ = float(sys.argv[1]) if len(sys.argv) > 1 else 1.
HS = float(sys.argv[2]) if len(sys.argv) > 2 else .2
HT = float(sys.argv[3]) if len(sys.argv) > 3 else .5
W = np.array([-1., -GQ, 1.+GQ]); KA = abs(W); NZ = np.sqrt((1+GQ)/np.pi)          # omega = NZ exp(-KA.x^2/2) = zero mode of charge +1 along dz
OM = KA/2
# ---------- one-dimensional kernels, exp(-kappa s) taken out
def kern(Q, s, i):
    """(prefactor, alpha - beta, beta):  K(x,x') = pref exp(-(alpha-beta)(x^2+x'^2)/2 - beta (x-x')^2/2)"""
    if Q == 0: return 1/np.sqrt(4*np.pi*s), 0*s, 1/(2*s)
    k = KA[i]; d = -np.expm1(-4*k*s); return np.sqrt(k/np.pi/d), k*np.tanh(k*s), 2*k*np.exp(-2*k*s)/d
def solve(D, B):
    """det and inverse of diag(D_i + sum_j B_ij) - B by elimination with positive terms only (no loss of digits for s -> 0); D: list, B: dict (i<j)"""
    n = len(D)
    if n == 1: return D[0], {(0,0): 1/D[0]}
    k = n-1; b = [B.get((i,k), 0.) for i in range(k)]; p = D[k]+sum(b); D2 = [D[i]+b[i]*D[k]/p for i in range(k)]
    B2 = {(i,j): B.get((i,j),0.)+b[i]*b[j]/p for i in range(k) for j in range(i+1,k)}; det, C = solve(D2, B2)
    for i in range(k): C[(i,k)] = C[(k,i)] = sum(b[m]*C[(m,i)] for m in range(k))/p
    C[(k,k)] = 1/p+sum(b[m]*C[(m,k)] for m in range(k))/p
    return det*p, C
E0 = lambda Q: abs(Q)*KA.sum()                                                    # 0-forms
E1 = lambda Q, k: abs(Q)*KA.sum()-2*Q*W[k]                                        # component k of 1-forms
# ---------- vertices.  A term = (coefficient, g, factors, kl): coefficient * exp(-g.x^2) * product of factors, factor (i,'x') = x_i, (i,'d') = d_i acting to the right
#            kl = None (unit matrix in the form index) or (k,l).  Every vertex: function (charge left, charge right) -> list of terms
def tplus(rep, a, b): return ((1. if rep == 2 else np.sqrt(2.)) if a == b+1 else 0.)
def lin_beta(rep, a, b, comp):
    """first order in beta: comp = list of (i, coefficient, g, factors) = the field beta_i.  Terms: -(d_i + Qa w_i) beta_i T_+ + beta_i T_-(d_i - Qb w_i), and the commutator part"""
    out = []; f = tplus(rep,a,b)+tplus(rep,b,a)
    for (i, c, g, fac) in comp:
        for (c2, g2, fac2) in deriv(i, c, g, fac):                                # d_i beta_i
            if a == b+1: out.append((-f*c2, g2, fac2, None))
        if a == b+1:
            out.append((-f*c, g, fac+[(i,'d')], None)); out.append((-f*a*W[i]*c, g, fac+[(i,'x')], None))
        else:
            out.append((f*c, g, fac+[(i,'d')], None)); out.append((-f*b*W[i]*c, g, fac+[(i,'x')], None))
        for k in range(3):                                                        # T_-: row k, column i: (d_k + w_k) beta_i ;  T_+: row i, column k
            kl = (k,i) if b == a+1 else (i,k)
            out += [(f*c2, g2, fac2, kl) for (c2,g2,fac2) in deriv(k, c, g, fac)]+[(f*W[k]*c, g, fac+[(k,'x')], kl)]
    return collect(out)
def deriv(k, c, g, fac):
    """d_k of c exp(-g x^2) prod(x factors)"""
    out = [(-2*g[k]*c, g, fac+[(k,'x')])]
    for j,(i,t) in enumerate(fac):
        if i == k: out.append((c, g, fac[:j]+fac[j+1:]))
    return out
def collect(terms):
    """adds terms with the same Gaussian object, factors and indices"""
    d = {}
    for (c,g,fac,kl) in terms:
        key = (id(g), tuple(sorted(fac)), kl)
        if key in d: d[key] = (d[key][0]+c,)+d[key][1:]
        else: d[key] = (c, g, sorted(fac), kl)
    return [v for v in d.values() if np.any(np.abs(v[0]) > 1e-15*(1+0*np.abs(v[0])))]
def wt(rep): return {1:.5, 0:-.5} if rep == 2 else {1:1., 0:0., -1:-1.}           # T3 as function of Q for (1,0); for the dual doublet (0,-1): T3 = Q + 1/2
class Rep:
    def __init__(s, name): s.name = name; s.r = 3 if name == '3' else 2; s.ch = {'3':(1,0,-1), '2':(1,0), '2d':(0,-1)}[name]; s.T = (lambda Q: float(Q)) if name == '3' else (lambda Q: Q-.5) if name == '2' else (lambda Q: Q+.5)
REPS = {3: [(Rep('3'),1.)], 2: [(Rep('2'),.5), (Rep('2d'),.5)]}
gW = tuple(OM); gW2 = tuple(2*OM)
V1 = lambda R,a,b: lin_beta(R.r, a, b, [(2, NZ, gW, [])]) if abs(a-b) == 1 else []
def TT(R, a):                                                                     # T_- T_+ , T_+ T_- , on the state of charge a
    f = 1. if R.r == 2 else 2.; return (f if a+1 in R.ch else 0.), (f if a-1 in R.ch else 0.)
def contact(R, a, b):                                                             # omega^2 T_-T_+ 1  + omega^2 [T_+,T_-] e_zz
    if a != b: return []
    mp, pm = TT(R,a); return [(NZ**2*mp, gW2, [], None), (NZ**2*(pm-mp), gW2, [], (2,2))]
def uvert(R, a, b, c, g):                                                         # first order in u = c exp(-g x^2): T lap u + 2 Q T w.grad u - 2 T d_k d_l u
    if a != b or R.T(a) == 0: return []
    T = R.T(a); out = []; lap = sum(-2*g[i] for i in range(3)); out.append((T*c*lap, g, [], None))
    for i in range(3):
        out.append((T*c*(4*g[i]**2-4*a*W[i]*g[i]), g, [(i,'x'),(i,'x')], None))
        for l in range(3):
            out.append((-2*T*c*4*g[i]*g[l], g, sorted([(i,'x'),(l,'x')]), (i,l)))
        out.append((4*T*c*g[i], g, [], (i,i)))
    return out
def cross(R, a, b, c, g):                                                         # beta1 with u1:  -omega u_z (T_- T + T T_+) 1 + omega (u_k T_- at (k,z), u_l T_+ at (z,l))
    if abs(a-b) != 1: return []
    f = tplus(R.r,a,b)+tplus(R.r,b,a); gg = tuple(x+y for x,y in zip(g,gW)); co = NZ*c; T = R.T(b) if b == a+1 else R.T(a)
    out = [(-f*T*co*(-2*g[2]), gg, [(2,'x')], None)]
    for k in range(3): out.append((f*co*(-2*g[k]), gg, [(k,'x')], (k,2) if b == a+1 else (2,k)))
    return out
# ---------- trace of a chain of vertices at given times
def isserlis(f, C):
    if not f: return 1.
    if len(f) == 1: return 0.
    a, r = f[0], 0.
    for k in range(1, len(f)):
        b = f[k]; rest = isserlis(f[1:k]+f[k+1:], C)
        if isinstance(rest, float) and rest == 0.: continue
        r = r+sum(va*vb*C[(i,j)] for i,va in a.items() for j,vb in b.items())*rest
    return r
def chain(R, verts, S):
    """sum over charges of  Tr_1 - 3 Tr_0  of  V_0 K(s_0) V_1 K(s_1) ...,  K(s_j) between V_j and V_(j+1)"""
    n = len(verts); N = len(S[0]); tot = np.zeros(N)
    for ch in itertools.product(R.ch, repeat=n):                                  # ch[j] = charge in K(s_j); V_j: ch[j] -> ch[j-1]
        lists = [verts[j](R, ch[j-1], ch[j]) for j in range(n)]
        if any(not l for l in lists): continue
        KK = [[kern(ch[j], S[j], i) for j in range(n)] for i in range(3)]
        w1 = [np.exp(-sum(S[j]*E1(ch[j],k) for j in range(n))) for k in range(3)]; w0 = np.exp(-sum(S[j]*E0(ch[j]) for j in range(n)))
        cache = {}
        def gauss(gs):
            key = tuple(id(g) for g in gs)
            if key not in cache:
                C = []; pref = 1.
                for i in range(3):
                    d = [2*gs[j][i]+0. for j in range(n)]; B = {}
                    for j in range(n):
                        P, ab, be = KK[i][j]; l = (j+1) % n; pref = pref*P; d[j] = d[j]+ab; d[l] = d[l]+ab
                        if l != j: e = (min(j,l),max(j,l)); B[e] = B.get(e,0.)+be
                    det, c = solve(d, B); pref = pref*(2*np.pi)**(n/2)/np.sqrt(det); C.append(c)
                cache[key] = (pref, C, {})
            return cache[key]
        for terms in itertools.product(*lists):
            kls = [t[3] for t in terms]
            # parity
            cnt = [0,0,0]
            for t in terms:
                for (i,_) in t[2]: cnt[i] += 1
            if any(x % 2 for x in cnt): continue
            # weight of the form index
            if all(k is None for k in kls): wgt = sum(w1)-3*w0
            else:
                wgt = 0.
                for k0 in range(3):                                               # k0 = index left of V_0; trace closes
                    k = k0; e = 0.; ok = True
                    for j in range(n):
                        if kls[j] is not None:
                            if kls[j][0] != k: ok = False; break
                            k = kls[j][1]
                        e = e+S[j]*E1(ch[j],k)
                    if ok and k == k0: wgt = wgt+np.exp(-e)
                if isinstance(wgt, float): continue
            pref, C, memo = gauss([t[1] for t in terms]); val = pref*wgt
            for t in terms: val = val*t[0]
            for i in range(3):
                f = []; kf = []
                for j,t in enumerate(terms):
                    for (ii,ty) in t[2]:
                        if ii != i: continue
                        kf.append((j,ty)); l = (j+1) % n; P, ab, be = KK[i][j]
                        f.append({j:1.} if ty == 'x' else ({j:-ab-be, l:be} if l != j else {j:-ab}))
                key = (i, tuple(kf))
                if key not in memo: memo[key] = isserlis(f, C[i])
                val = val*memo[key]
            tot += val
    return tot
# ---------- quadrature: simplex by tanh-sinh, half line by exp(y + .004 y^3)
def unit(h):
    v = np.arange(-int(3.1/h), int(3.1/h)+1)*h; y = np.pi*np.sinh(v); a = 1/(1+np.exp(-y)); b = 1/(1+np.exp(y)); return a, b, h*np.pi*np.cosh(v)*a*b
def half(h, lo=-9., hi=14.): y = np.arange(np.ceil(lo/h), np.floor(hi/h)+1)*h; s = np.exp(y+.004*y**3); return s, h*s*(1+.012*y*y)
def simplex(n, t, h):
    a, b, w = unit(h)
    if n == 1: return [np.array([t])], np.array([1.])
    if n == 2: return [t*a, t*b], t*w
    if n == 3:
        A, B = np.meshgrid(range(len(a)), range(len(a)), indexing='ij'); A = A.ravel(); B = B.ravel()
        return [t*a[A], t*b[A]*a[B], t*b[A]*b[B]], t*t*w[A]*w[B]*b[A]
    A, B, C = [x.ravel() for x in np.meshgrid(*[range(len(a))]*3, indexing='ij')]
    return [t*a[A]*a[B], t*a[A]*b[B], t*b[A]*a[C], t*b[A]*b[C]], t**3*w[A]*w[B]*w[C]*a[A]*b[A]
def u1par(s): f = [1+4*k*s for k in KA]; return -NZ**2/np.sqrt(f[0]*f[1]*f[2]), tuple(k/x for k,x in zip(KA,f))      # lap u1 = omega^2
def cpar(tau, su):
    """(D0 on charge 1) c = 2 omega d_z u1:  c = int dtau dsu co z exp(-g x^2)"""
    c, g = u1par(su); co = 2*NZ*c*(-2*g[2])*np.exp(-tau*KA.sum()); gg = []
    for i in range(3):
        P, ab, be = kern(1, tau, i); al = ab+be; m = ab+2*(g[i]+OM[i]); d = m+be; co = co*P*np.sqrt(2*np.pi/d); gg.append(.5*(ab+be*m/d))
        if i == 2: co = co*be/d
    return co, tuple(gg)
def tens(w, *ex):
    """outer product of simplex points with extra parameters"""
    idx = np.meshgrid(np.arange(len(w)), *[np.arange(len(e[1])) for e in ex], indexing='ij'); idx = [i.ravel() for i in idx]
    W = w[idx[0]]
    for e,i in zip(ex, idx[1:]): W = W*e[1][i]
    return idx[0], [e[0][i] for e,i in zip(ex, idx[1:])], W
def HX(t, R, h):
    """order X without the u1 term, H(t)"""
    S, w = simplex(2, t, h); r = t/2*np.sum(w*chain(R, [V1,V1], S)); S, w = simplex(1, t, h); return r-t*np.sum(w*chain(R, [contact], S))
def HXX(t, R, h):
    """order X^2 without the u2 term: list of pieces"""
    h1 = 1.25*h if h < .2 else .25; eh = .45 if h >= .2 else .33; U = half(eh); out = []
    S, w = simplex(4, t, h); r = 0.
    for k in range(0, len(w), 20000): sl = slice(k, k+20000); r += np.sum(w[sl]*chain(R, [V1]*4, [s[sl] for s in S]))
    out.append(t/4*r)                                                                                              # V1^4
    S, w = simplex(3, t, h); out.append(-t*np.sum(w*chain(R, [contact,V1,V1], S)))                                # contact V1 V1
    j, (su,), ww = tens(w, U); c, g = u1par(su); r = 0.
    for k in range(0, len(ww), 40000):
        sl = slice(k,k+40000); cc = c[sl]; gg = tuple(x[sl] for x in g); r += np.sum(ww[sl]*chain(R, [lambda R,a,b: uvert(R,a,b,cc,gg), V1, V1], [s[j[sl]] for s in S]))
    out.append(-t*r)                                                                                               # u1 V1 V1
    S, w = simplex(2, t, h); out.append(t/2*np.sum(w*chain(R, [contact,contact], S)))
    j, (su,), ww = tens(w, U); c, g = u1par(su); SS = [s[j] for s in S]
    out.append(t*np.sum(ww*chain(R, [contact, lambda R,a,b: uvert(R,a,b,c,g)], SS)))
    out.append(t*np.sum(ww*chain(R, [V1, lambda R,a,b: cross(R,a,b,c,g)], SS)))
    gg = tuple(x+y for x,y in zip(g,gW)); out.append(t*np.sum(ww*chain(R, [V1, lambda R,a,b: lin_beta(R.r,a,b,[(2,NZ*c,gg,[])]) if abs(a-b) == 1 else []], SS)))
    j, (su,sv), ww = tens(w, U, U); c, g = u1par(su); c2, g2 = u1par(sv); SS = [s[j] for s in S]
    out.append(t/2*np.sum(ww*chain(R, [lambda R,a,b: uvert(R,a,b,c,g), lambda R,a,b: uvert(R,a,b,c2,g2)], SS)))
    j, (tau,sv), ww = tens(w, U, U); ok = tau < 12; j, tau, sv, ww = j[ok], tau[ok], sv[ok], ww[ok]; co, gc = cpar(tau, sv); SS = [s[j] for s in S]
    comp = lambda co, gc: [(i, c_, g_, f_) for i in range(3) for (c_,g_,f_) in deriv(i, co, gc, [(2,'x')])+[(-W[i]*co, gc, [(2,'x'),(i,'x')])]]
    r = 0.
    for k in range(0, len(ww), 40000):
        sl = slice(k,k+40000); cc = co[sl]; gg = tuple(x[sl] for x in gc); r += np.sum(ww[sl]*chain(R, [V1, lambda R,a,b: lin_beta(R.r,a,b,comp(cc,gg)) if abs(a-b) == 1 else []], [s[sl] for s in SS]))
    out.append(t*r)                                                                                                # V1 with (d - w')c
    # single vertices: T^2 (grad u1)^2, and beta1 with beta3
    S, w = simplex(1, t, h); j, (su,sv), ww = tens(w, U, U); c, g = u1par(su); c2, g2 = u1par(sv); SS = [s[j] for s in S]; gs = tuple(x+y for x,y in zip(g,g2))
    out.append(-t*np.sum(ww*chain(R, [lambda R,a,b: [(R.T(a)**2*c*c2*4*g[i]*g2[i], gs, [(i,'x'),(i,'x')], None) for i in range(3)] if a == b and R.T(a) else []], SS)))
    def bb(comp):
        def f(R,a,b):
            if a != b: return []
            mp, pm = TT(R,a); r = []
            for (i,c_,g_,f_) in comp:
                if i == 2: r.append((2*NZ*c_*mp, g_, f_, None))
                r.append((NZ*c_*(pm-mp), g_, f_, (2,i))); r.append((NZ*c_*(pm-mp), g_, f_, (i,2)))
            return r
        return f
    j, (su,), ww = tens(w, U); c, g = u1par(su); gg = tuple(x+2*y for x,y in zip(g,gW)); out.append(-t*np.sum(ww*chain(R, [bb([(2,NZ*c,gg,[])])], [s[j] for s in S])))
    j, (tau,sv), ww = tens(w, U, U); ok = tau < 12; j, tau, sv, ww = j[ok], tau[ok], sv[ok], ww[ok]; co, gc = cpar(tau, sv); cm = comp(co, gc); gt = tuple(x+y for x,y in zip(gc,gW)); cm = [(i,c_,gt,f_) for (i,c_,g_,f_) in cm]
    out.append(-t*np.sum(ww*chain(R, [bb(cm)], [s[j] for s in S])))
    return np.array(out)
def job(a):
    kind, t, r, h = a; tot = 0
    for R, m in REPS[r]: tot = tot+m*(HX(t,R,h) if kind == 'A' else HXX(t,R,h))
    return tot
if __name__ == '__main__':
    print("gradients (1, %.3f, -%.3f), steps %.3f, %.3f" % (GQ, 1+GQ, HS, HT))
    k1 = .5*NZ**2*np.prod(np.sqrt(np.pi/KA)); print("k1 = %.7f" % k1)
    lo, hi = np.log(3e-5), np.log(70.); y = np.arange(np.ceil(lo/HT), np.floor(hi/HT)+1)*HT; ts = np.exp(y)
    with Pool(10) as pool:
        for r in (2, 3):
            f = np.array(pool.map(job, [('A',t,r,.1) for t in ts], chunksize=1))/ts                                # t * H/t^2
            g = np.array(pool.map(job, [('B',t,r,HS) for t in ts], chunksize=1)); G = g.sum(1)/ts
            def integrate(F, name):
                # tails: small t: a t^(1/2) + b t + c t^(3/2) through the first three points; large t: c t^(-3/2) + d t^(-5/2) through the last two; same trapezoid step, summed geometrically
                P = (.5,1.,1.5); cs = np.linalg.solve(np.array([[ts[i]**e for e in P] for i in range(3)]), F[:3]); left = HT*sum(c*ts[0]**e/(np.exp(e*HT)-1) for c,e in zip(cs,P))
                P2 = (1.5,2.5); ds = np.linalg.solve(np.array([[ts[i]**-e for e in P2] for i in (-2,-1)]), F[-2:]); right = HT*sum(c*ts[-1]**-e/(np.exp(e*HT)-1) for c,e in zip(ds,P2))
                p = -np.log(F[-1]/F[-2])/HT
                print("  R = %d  %s: integral dt H/t^2 = %.7f   (tails %.2e, %.2e; exponent at small t %.3f, at large t -%.3f)" % (r, name, HT*F.sum()+left+right, left, right, np.log(F[1]/F[0])/HT, p), flush=True)
            integrate(f, "A (order X,   without u1 tadpole)"); integrate(G, "B (order X^2, without u2 tadpole)")
            for i in range(0, len(ts), max(1,len(ts)//8)): print("     t = %.3e  H_X/t = %+.8e   H_XX/t = %+.8e   largest single piece %.2e" % (ts[i], f[i], G[i], abs(g[i]/ts[i]).max()), flush=True)
