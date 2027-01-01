# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Recomputes the coefficient a1 of arXiv:2611.25022 (4.9) with explicit matrices of all 11d fields (no Casimirs, no SO(10) irreps).
# 1. coefficients of Str(E^a A^2b) from the winding sum; 2. vanishing of Str below 8 generators; 3. Str E^4 against the known R^4 term;
# 4. the supertrace on the D0 background; 5. a0 and a1.
import numpy as np, itertools, math
from fractions import Fraction as Fr
from scipy.special import zeta
import sympy as sp
# --- 1
e,x=sp.symbols('e x')   # x=A^2
pol=0
for a in range(5):
    b=4-a
    # -1/2 * 2 zeta(3)/l^3 * (4pi)^(-11/2) * (-1)^a/(a!(2b)!) * Gamma(11/2-a) 4^(11/2-a)
    c=sp.Rational(-1,2)*2*sp.Integer(-1)**a/(sp.factorial(a)*sp.factorial(2*b))*sp.gamma(sp.Rational(11,2)-a)*4**(sp.Rational(11,2)-a)/(4*sp.pi)**sp.Rational(11,2)
    pol+=c*e**a*x**b
print('winding sum / [-(E-A2)^3(E-9A2)/(12288 pi^5)] =',sp.simplify(pol/(-(e-x)**3*(e-9*x)/(12288*sp.pi**5))))
# --- representations of so(D) as functions of an antisymmetric matrix
D=11
def gammas(D):
    X=np.array([[0,1],[1,0]],complex);Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1,-1]).astype(complex);I=np.eye(2)
    k=D//2;G=[]
    for i in range(k):
        for P in (X,Y):
            M=np.eye(1)
            for j in range(k): M=np.kron(M, Z if j<i else (P if j==i else I))
            G.append(M)
    M=np.eye(1)
    for j in range(k): M=np.kron(M,Z)
    G.append(M); return G[:D]
G=gammas(D)
idx2=list(itertools.combinations(range(D),2)); idx3=list(itertools.combinations(range(D),3))
V={}
for a,b in idx2:
    m=np.zeros((D,D));m[a,b]=1;m[b,a]=-1;V[a,b]=m
I1=np.eye(D)
def proj(r,sym):   # isometric embedding of Lambda^r or Sym^2 into V^{tensor r}
    L=[]
    if sym:
        for a in range(D):
            for b in range(a,D):
                v=np.zeros((D,D)); v[a,b]+=1; v[b,a]+=1; L.append((v/np.linalg.norm(v)).ravel())
    else:
        from sympy.combinatorics.permutations import Permutation
        for t in itertools.combinations(range(D),r):
            v=np.zeros((D,)*r)
            for p in itertools.permutations(range(r)): v[tuple(t[i] for i in p)]=Permutation(list(p)).signature()
            L.append((v/np.linalg.norm(v)).ravel())
    return np.array(L).T
import scipy.sparse as ss
P2s=ss.csr_matrix(proj(2,True));P2=ss.csr_matrix(proj(2,False));P3=ss.csr_matrix(proj(3,False))
S=lambda m:ss.csr_matrix(m); I=ss.identity(D,format='csr')
def reps(ab):
    v=S(V[ab]); t2=ss.kron(v,I)+ss.kron(I,v); t3=ss.kron(ss.kron(v,I),I)+ss.kron(ss.kron(I,v),I)+ss.kron(ss.kron(I,I),v)
    s=S(0.5*G[ab[0]]@G[ab[1]])
    return {'S2':P2s.T@t2@P2s,'L3':P3.T@t3@P3,'L2':P2.T@t2@P2,'V':v,'1':S(np.zeros((1,1))),
            'VS':ss.kron(v,ss.identity(32))+ss.kron(I,s),'S':s}
J={ab:{k:m.toarray() for k,m in reps(ab).items()} for ab in idx2}
W={'S2':1,'L3':1,'L2':-2,'V':1,'1':-4,'VS':-.5,'S':1.5}
# normalisation: Gamma = 1/2 Str' log, and (3.5) uses -1/2 inside the winding sum with Str = these weights
def Str(f): return sum(w*np.trace(f(k)) for k,w in W.items())
n0=sum(w*J[0,1][k].shape[0] for k,w in W.items()); print('Str 1 =',n0)
rng=np.random.default_rng(1)
def rnd(): 
    c=rng.normal(size=len(idx2)); return {k:sum(ci*J[ab][k] for ci,ab in zip(c,idx2)) for k in W}
R=[rnd() for _ in range(8)]
for n in (2,4,6,8):
    def f(k):
        M=np.eye(J[0,1][k].shape[0],dtype=complex)
        for r in R[:n]: M=M@r[k]
        return M
    big=max(abs(np.trace(f(k))) for k in W); print('random product of',n,'generators: Str/size =',abs(Str(f))/big)
# --- curvature operator E=-1/4 R_MNPQ J^MN J^PQ
def Eop(Rm):
    out={}
    for k in W:
        M=0
        for (a,b) in idx2:
            for (c,d) in idx2:
                if abs(Rm[a,b,c,d])>1e-14: M=M-Rm[a,b,c,d]*J[a,b][k]@J[c,d][k]
        out[k]=M
    return out
def Wey(R):  # Gubser-Klebanov-Tseytlin W = C^{hmnk}C_{pmnq}C_h^{rsp}C^q_{rsk} + 1/2 C^{hkmn}C_{pqmn}C_h^{rsp}C^q_{rsk}
    X=np.einsum('hrsp,qrsk->hpqk',R,R)
    return np.einsum('hmnk,pmnq,hpqk->',R,R,X,optimize=True)+.5*np.einsum('hkmn,pqmn,hpqk->',R,R,X,optimize=True)
def schw():   # coordinates 0=flat line, 1=w, 2=r, 3..10 = sphere; units r0^7/(c^2 r^9)
    R=np.zeros((D,)*4)
    def put(a,b,v): R[a,b,a,b]=R[b,a,b,a]=v; R[a,b,b,a]=R[b,a,a,b]=-v
    put(1,2,28.)
    for i in range(3,11):
        put(1,i,-3.5);put(2,i,-3.5)
        for j in range(i+1,11): put(i,j,1.)
    return R
def ricciflat_rand():   # random algebraic curvature tensor, Ricci-flat, in 10 directions
    m=10; A=rng.normal(size=(m,)*4); A=A-A.transpose(1,0,2,3);A=A-A.transpose(0,1,3,2);A=A+A.transpose(2,3,0,1)
    A=A-(A+A.transpose(0,2,3,1)+A.transpose(0,3,1,2))/3
    g=np.eye(m);Ric=np.einsum('abcb->ac',A);s=np.trace(Ric);Sc=(Ric-s*g/(2*(m-1)))/(m-2)
    K=lambda h:np.einsum('ac,bd->abcd',h,g)+np.einsum('bd,ac->abcd',h,g)-np.einsum('ad,bc->abcd',h,g)-np.einsum('bc,ad->abcd',h,g)
    A=A-K(Sc); R=np.zeros((D,)*4);R[1:,1:,1:,1:]=A; return R
Rs=schw(); E=Eop(Rs)
print('Ricci =',np.abs(np.einsum('abcb->ac',Rs)).max())
for nm,Rx in (('Schwarzschild',Rs),('random Ricci-flat 1',ricciflat_rand()),('random Ricci-flat 2',ricciflat_rand())):
    Ex=Eop(Rx); print(nm,': Str E^4 / (48 W) =',(Str(lambda k:np.linalg.matrix_power(Ex[k],4))/(48*Wey(Rx))).real)
# --- D0 background: A0 = 7/2 * (-i J_12), A0^2 = -(49/4) J_12^2
A2={k:-49/4*J[1,2][k]@J[1,2][k] for k in W}
Q=Str(lambda k:np.linalg.matrix_power(E[k]-A2[k],3)@(E[k]-9*A2[k])).real
print('Q =',Q,' paper:',-1633622445/512,' without the gauge field:',Str(lambda k:np.linalg.matrix_power(E[k],4)).real)
pi=math.pi; d0=240*pi**5; vol8=2*pi**4.5/math.gamma(4.5)
# a0 from the horizon entropy: S = A_10(Einstein)/4G, 16 pi G=(2pi)^7, e^{-2phi}=(d0/(2pi)^2)^2 r^{21/2}, sphere radius^2=r^{-3/2}
s=lambda r0: 4*pi/(2*pi)**7*(d0/(2*pi)**2)**2*r0**10.5*vol8*r0**(-6)      # = 2pi * 2/(2kappa^2) * area * e^{-2phi}, per N^2
r0=lambda T:(4*pi*T/(7*d0**(1/3)))**.4
sT=s(r0(1.)); a0=sT*9/14     # E=int T dS, S=s1 T^{9/5} -> E=9/14 s1 T^{14/5}
print('a0 =',a0)
F1=-zeta(3)/(12288*pi**5)*(d0/(2*pi)**2)**2*vol8/(2*pi)**2*(2/33)*Q*r0(1.)**11.5*d0**(1/3)
print('F coefficient =',F1,' a1 = (1-23/5) F1 =',(1-23/5)*F1,' paper: -12.375')
