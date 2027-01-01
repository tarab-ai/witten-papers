# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# The term z^6 ln z: two loops of 7d super Yang-Mills (UV logarithm of D^2F^4 type) plus exchange of one 11d graviton.
#  1  colour: sum over permutations of  s e I^P + s f I^NP  with 7d UV logarithms 1/10 and 1/15 (arXiv 2312.13112 eqs. 6.5, 6.6; Bern et al.), from structure constants,
#     for SU(k) (check of eq. 6.7) and for SO(2n); decomposition on  SA = s A_12 + t A_14 + u A_13  and  SB = u B(1234) + t B(1342) + s B(1423).
#  2  matrix element of D^2 Tr F^4 in the background: coefficient c3 of e^3 in the type IIA disc amplitude (there the operator has the coefficient zeta(3) a'^3).
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'constant-c'))
import numpy as np, itertools, mpmath as mp
rng = np.random.default_rng(5)
def su(k):                                            # hermitian, Tr T_a T_b = 1/2 delta
    T = []
    for i in range(k):
        for j in range(i):
            m = np.zeros((k,k),complex); m[i,j] = m[j,i] = .5; T.append(m); m = np.zeros((k,k),complex); m[i,j] = -.5j; m[j,i] = .5j; T.append(m)
    for l in range(1,k): m = np.diag([1.]*l+[-l]+[0]*(k-l-1)).astype(complex); T.append(m/np.sqrt(2*l*(l+1)))
    return np.array(T)
def so(N):                                            # hermitian, Tr_V T_a T_b = delta: roots of the same length as those of SU(n)
    T = []
    for i in range(N):
        for j in range(i): m = np.zeros((N,N),complex); m[i,j] = 1j; m[j,i] = -1j; T.append(m/np.sqrt(2))
    return np.array(T)
def analyse(name, T, order, nv):
    """nv: Tr T_a T_b = nv delta; order = order of the finite group Gamma of C^2/Gamma"""
    d = len(T); F = np.einsum('aij,bjk,cki->abc', T, T, T, optimize=True); f = (-1j*(F-F.transpose(1,0,2))/nv).real   # [Ta,Tb] = i f_abc Tc
    M = f                                             # (M_a)_bc = f_abc
    Ms = lambda v: np.einsum('a,abc->bc', v, f)
    rows = []; rhs = []
    for _ in range(12):
        x = rng.normal(size=(4,d)); m = [Ms(v) for v in x]; t = [np.einsum('a,aij->ij', v, T) for v in x]
        # planar double box: legs 1,2 on the left loop, 3,4 on the right loop; middle rung shared
        # left triangle-box: L^{xy} = (m_1 m_2)_{x y} path with ends x,y; rung: f_{x r x'} f_{y r y'}
        def planar(i,j,k,l): A = m[i]@m[j]; B = m[k]@m[l]; return np.einsum('xy,xrw,yrv,vw->', A, f, f, B, optimize=True)
        # non-planar: legs 1,2 on one line; 3 and 4 on the two other lines between the cubic vertices. Minus sign: orientation of the two cubic vertices, fixed by (A.28), see part 0
        def nonpl(i,j,k,l): A = m[i]@m[j]; return -np.einsum('xy,xab,ycd,ac,bd->', A, f, f, m[k], m[l], optimize=True)
        s, u = rng.normal(size=2); tt = -s-u; inv = {1:s, 2:u, 3:tt}                                     # s = (12), u = (13), t = (14)
        tot = 0
        for p,q,r in itertools.permutations((1,2,3)): tot += inv[p]*(planar(0,p,q,r)/10+nonpl(0,p,q,r)/15)
        A = lambda i,j,k,l: .25*(x[i]@x[j])*(x[k]@x[l]); B = lambda i,j,k,l: np.trace(t[i]@t[j]@t[k]@t[l]).real
        rows.append([s*A(0,1,2,3)+tt*A(0,3,1,2)+u*A(0,2,1,3), u*B(0,1,2,3)+tt*B(0,2,3,1)+s*B(0,3,1,2)]); rhs.append(tot)
    sol, res, rank, _ = np.linalg.lstsq(np.array(rows), np.array(rhs), rcond=None)
    return sol, np.abs(np.array(rows)@sol-np.array(rhs)).max()/np.abs(rhs).max(), rank
print("0. orientation: planar contraction / e and non-planar contraction / f of eq. (A.28), best ratio and residual")
for k in (2,3,4,5):
    T = su(k); d = len(T); F = np.einsum('aij,bjk,cki->abc',T,T,T,optimize=True); f = (-1j*(F-F.transpose(1,0,2))/.5).real; rows = [[],[],[],[]]
    for _ in range(8):
        x = rng.normal(size=(4,d)); m = [np.einsum('a,abc->bc',v,f) for v in x]; t = [np.einsum('a,aij->ij',v,T) for v in x]
        A = lambda i,j,a,b: .25*(x[i]@x[j])*(x[a]@x[b]); B = lambda i,j,a,b: np.trace(t[i]@t[j]@t[a]@t[b]).real
        rows[0].append(np.einsum('xy,xrw,yrv,vw->',m[0]@m[1],f,f,m[2]@m[3],optimize=True)); rows[1].append(3*k*A(0,1,2,3)+(2+k*k)*B(0,1,2,3)-4*B(0,3,1,2)+2*B(0,2,3,1))
        rows[2].append(-np.einsum('xy,xab,ycd,ac,bd->',m[0]@m[1],f,f,m[2],m[3],optimize=True)); rows[3].append(k*(2*A(0,1,2,3)-A(0,2,3,1)-A(0,3,1,2))+2*B(0,1,2,3)+2*B(0,2,3,1)-4*B(0,3,1,2))
    R = [np.array(r) for r in rows]; q1 = R[0]@R[1]/(R[1]@R[1]); q2 = R[2]@R[3]/(R[3]@R[3])
    print("   SU(%d): %.9f (%.0e)   %.9f (%.0e)" % (k, q1, abs(R[0]-q1*R[1]).max(), q2, abs(R[2]-q2*R[3]).max()))
mp.mp.dps = 20; G = mp.gamma
c7 = (4*mp.pi)**(-mp.mpf(7)/2)*G(.5)*G(2.5)*G(.5)/(G(3)*G(1)*G(3))*2*mp.pi**3.5/G(3.5)/(2*mp.pi)**7/2
print("   planar 7d logarithm from the massless vacuum integral with powers 3,3,1, times 10 (4 pi)^7/pi:", mp.nstr(c7*10*(4*mp.pi)**7/mp.pi, 12), "(must be 1)")
# relative normalisation.  planar loop series: tree x (1 - g^2 k st I1 + g^4 k^2 st (|s| I2(s,t) + |t| I2(t,s)) ...), Euclidean region s,t < 0, I > 0  (Bern-Dixon-Smirnov form, integrand valid in every dimension)
#   => 1/(st) + u g^4 k^2 c7 ln(1/(l^2 mu)),  while the disc gives 1/(st) - zeta(2) a'^2 + u zeta(3) a'^3:  the same sign.
gl = 2*(2*mp.pi)**4; print("   g^4 c7 / l^6 = pi^2/160 :", mp.nstr(gl**2*c7/(mp.pi**2/160), 12), " ; with ln(1/(l^2 mu)) = 2 ln(1/z), e = 2 a' mu :  zeta(3) a'^3 e^3-term -> c3 (pi^2/zeta(3)) (k^2/10) z^6 ln(1/z)")
print("1. colour part of the two-loop logarithm = cA SA + cB SB  (normalised so that SU(k) gives cA = k)")
n3 = analyse("SU(3)", su(3), 3, .5)[0][0]/3; res = {}
for name, T, order, nv in [("SU(%d)" % k, su(k), k, .5) for k in (3,4,5)]+[("SO(%d)" % N, so(N), 2*N-8, 1.) for N in (8,10,12)]:
    (cA, cB), err, rank = analyse(name, T, order, nv); cA /= n3; cB /= n3; res[name] = (cA, cB, order)
    print("   %-7s cA = %8.4f  (order of Gamma: %2d)   cB = %8.4f%s   fit residual %.0e, rank %d" % (name, cA, order, cB, "  = -(2+k^2/10): %.4f" % -(2+order**2/10) if name[1] == 'U' else "", err, rank))
k = 2; print("   SU(2): only one structure, SB = -SA; cA = 2, cB = -(2+4/10), graviton exchange removes cA SA")
print("2. type IIA disc amplitude at small angles: C = A sqrt(e/2) g_s^(1/3) (1 - c2 e^2 + c3 e^3 + c4 e^4 ...), angles pi (e, q e, 1-(1+q) e)")
mp.mp.dps = 30; c3s = {}
def F(a,x): return mp.hyp2f1(a,1-a,1,x)
def I(th):
    ld = [2*mp.psi(0,1)-mp.psi(0,a)-mp.psi(0,1-a) for a in th]; pr = mp.fprod([mp.sin(mp.pi*a) for a in th])
    def W(t):
        x = mp.e**(-t); p = mp.mpf(1)
        for a,l in zip(th,ld): p *= F(a,x)*(F(a,1-x) if t < 20 else mp.sin(mp.pi*a)/mp.pi*(t+l))
        return mp.sqrt(pr/p)/(1-x)
    T = mp.mpf(70); tail = mp.pi**1.5*mp.quad(lambda u: 2*u/mp.sqrt(mp.fprod([u*u+l for l in ld])), [mp.sqrt(T),30,300,3000,mp.inf])
    return 2*(mp.quad(W,[mp.log(2),1.5,4,10,20,40,T])+tail)
def small(q):                                         # int_0^inf dt/sqrt(prod (t eps_i + 1)) form of the small-angle law: I -> 2 pi^(3/2) int dt / sqrt(prod(t+1/eps_i))
    return 2*mp.pi**1.5*mp.quad(lambda u: 2*u/mp.sqrt((u*u+1)*(u*u+1/mp.mpf(q))*(u*u+1/(1+mp.mpf(q)))),[0,1,10,100,mp.inf])
for q in (1., .5, .25):
    es = [mp.mpf(j)/100 for j in (1,2,3,4,5,6)]; L = small(q); rows = mp.matrix(6,6); rhs = mp.matrix(6,1)
    for i,e in enumerate(es):
        r = I([1-e,1-q*e,(1+q)*e])/(L*mp.sqrt(e))
        rhs[i] = r
        for j,p in enumerate((0,2,3,4,5,6)): rows[i,j] = e**p
    c = mp.lu_solve(rows, rhs); c3s[q] = float(c[2]); print("   q = %.2f: fit constant %.8f (must be 1), c2 = %.5f, c3 = %.4f, c4 = %.3f" % (q, c[0], -c[1], c[2], c[3]))
print("3. relative term in C(z):  c3 (pi^2/zeta(3)) (-cB') z^6 ln(1/z), cB' = cB for SU(k), 2 cB for SO(2n) (Tr_V = 2 x fundamental of SU(2)_alpha)")
for q in c3s:
    for name, c in (("one field, SU(2)", 2.4), ("10, SO(10)", -2*res["SO(10)"][1])): print("   q = %.2f  %-17s coefficient of z^6 ln(1/z): %.3f" % (q, name, c3s[q]*np.pi**2/1.2020569*c))
