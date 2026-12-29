# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (a conjecture of Hausel). It has nothing to do with cryptography, code-breaking or security.
# Referee's own test of five-points.md 1.5: rank of H_c^4 -> H^4 from the intersection form on the components of the nilpotent cone.
# Chamber in which the space N of stable parabolic bundles is not empty: N = del Pezzo surface of degree 4 (P^2 blown up in 5 points).
# T^*N is open in M. Components of the nilpotent cone: N and Z_l = closure of the conormal bundle of the 16 lines l of N.
# N.N = c_2(T^*N) = 8.  N.Z_l = degree of the excess bundle T^*l on l = -2.  Z_l = O(1)-bundle over P^1 plus one fixed point = P^2, so Z_l.Z_l = chi = 3.
# Z_l.Z_l' = l.l' (transversal in the point of intersection).
import numpy as np, itertools
L=[]
for i in range(5):
    v=[0]*6; v[1+i]=-1; L.append(v)                 # E_i  (class d H - sum m_i E_i written as (d; m_i))
for i,j in itertools.combinations(range(5),2):
    v=[1]+[0]*5; v[1+i]=v[1+j]=1; L.append(v)        # H-E_i-E_j
L.append([2,1,1,1,1,1])
L=np.array(L); J=np.diag([1,-1,-1,-1,-1,-1]); A=L@J@L.T
assert len(L)==16 and all(np.diag(A)==-1)
Adj=A+np.eye(16,dtype=int); print("lines:",len(L),"; each meets",set(Adj.sum(1)),"others; intersection numbers",set(Adj.flatten()))
M=np.zeros((17,17),int); M[0,0]=8; M[0,1:]=M[1:,0]=-2; M[1:,1:]=Adj+3*np.eye(16,dtype=int)
ev=np.linalg.eigvalsh(M.astype(float))
print("17x17 intersection form: rank",np.linalg.matrix_rank(M),"; eigenvalues",{round(float(e),6):int(sum(abs(ev-e)<1e-6)) for e in ev})
print("number of components 17 = b_4; Euler number of M = 8+16 =",8+16,"= 1+6+17")
# 4 points: N = P^1 (chamber with stable bundles), 4 further points: affine D_4
D=np.diag([-2]*5); D[0,1:]=D[1:,0]=1
print("4 points: affine D_4, rank",np.linalg.matrix_rank(D))
# 6 points (not used in the text): sign and rank are not computed here.
# Third route: point count of the character variety with n generic semisimple classes in GL_2 (Frobenius formula, computed by hand):
# E(q) = ((q+1)^(n-2) (q^(n-2)+1) - 2^(n-1) q^(n-2)) / (q-1)^2.  E(1) = Euler number of M (homeomorphic by non-abelian Hodge theory).
import sympy as sp
q=sp.symbols('q')
for n in (4,5,6):
    e=sp.factor(sp.cancel(((q+1)**(n-2)*(q**(n-2)+1)-2**(n-1)*q**(n-2))/(q-1)**2)); print(f"n={n}: E(q) =",sp.expand(e),"; E(1) =",e.subs(q,1))
print("n=5: middle coefficient 12 = 1 (square of weight of the class in H^2) + 11 (pure part of H^4)")
