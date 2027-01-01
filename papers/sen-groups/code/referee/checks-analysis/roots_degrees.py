# Context (true and complete): pure mathematics, hyperkaehler geometry: moduli spaces of magnetic monopoles on R^3 and their
# square-integrable harmonic forms (generalisations of Sen's conjecture, hep-th/9402032).  Nothing here concerns cryptography,
# code-breaking or security.
#
# Exact (integer) checks of the bundles of Section 4.1 and of the periods.  Simple coroots a_i^, Gram matrix (a_i^,a_j^), a_i(a_j^)=(a_i^,a_j^)/nu_i.
#  1 two adjacent simple coroots: M^c is a T-bundle over R^3-{0} closed by a circle at 0 (Taub-NUT, Lee-Weinberg-Yi).  Theorem 4.1 gives over the sphere
#    [p_1-p_2] the T-bar bundle with a_1-degree a_1(m_2), a_2-degree -a_2(m_1).  Smooth closing needs: degree vector = primitive cocharacter
#    of T-bar in ker m^*, = the circle which collapses in the metric (K_xi with K->0 at r=0).
#  2 sum_i eta_i closed: sum over i of (m_i,m_j)omega_ij vanishes, i.e. symmetry, and the vector of degrees lies in ker m^* for every N=2 splitting.
#  3 periods of e^ on T-bar loops: 2 pi gcd(m_i nu_i); multiple of 2 pi nu_m.   4 exp(pi m) from SU(2) on x_i=(n_i,tau_i): m_i - sum_{j!=i} m_j = m mod 2Q^.
import numpy as np, itertools
from math import gcd
from functools import reduce
def cart(name):
    G={'A2':[[2,-1],[-1,2]],'B2':[[2,-2],[-2,4]],'G2':[[2,-3],[-3,6]],'A3':[[2,-1,0],[-1,2,-1],[0,-1,2]],'B3':[[2,-1,0],[-1,2,-2],[0,-2,4]],
       'C3':[[4,-2,0],[-2,4,-2],[0,-2,2]],'D4':[[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]],'F4':[[2,-1,0,0],[-1,2,-2,0],[0,-2,4,-2],[0,0,-2,4]]}[name]
    G=np.array(G); nu=np.diag(G)//2; C=np.array([[G[i,j]//nu[i] for j in range(len(G))] for i in range(len(G))])      # C[i,j]=a_i(a_j^)
    assert (C*nu[:,None]==G).all() and (np.diag(C)==2).all(); return G,nu,C
g0=lambda v:reduce(gcd,[abs(int(x)) for x in v])
for name in ('A2','B2','G2','A3','B3','C3','D4','F4'):
    G,nu,C=cart(name); r=len(G); ok1=[]
    for i,j in itertools.combinations(range(r),2):
        if G[i,j]==0: continue
        deg=np.zeros(r,int); deg[i]=C[i,j]; deg[j]=-C[j,i]; q=-G[i,j]
        # collapsing circle, from the metric: nu_i a_i(xi) = q = -nu_j a_j(xi) at unit angular speed
        coll=np.zeros(r,int); coll[i]=q//nu[i]; coll[j]=-(q//nu[j]); ms=np.zeros(r,int); ms[i]=nu[i]; ms[j]=nu[j]
        assert ms@deg==0 and g0(deg)==1 and (abs(deg)==abs(coll)).all() and (deg==-coll).all(); ok1.append((i+1,j+1,(int(deg[i]),int(deg[j]))))
    n2=0
    for m1 in itertools.product(range(3),repeat=r):
        for m2 in itertools.product(range(2),repeat=r):
            a,b=np.array(m1),np.array(m2)
            if not a.any() or not b.any(): continue
            m=a+b; d1,d2=C@b,-C@a                   # a_l-degrees of Q_1 (over [p1-p2]) and of Q_2 (over [p2-p1])
            assert (a*nu)@d1+(b*nu)@d2==0            # d(eta_1+eta_2)=0
            I=m>0; nm=1 if (nu[I]==1).any() else nu.max(); assert g0(m*nu)%nm==0
            assert ((a-b-m)%2==0).all(); n2+=1
    print(name,'nu=',nu,' pairs (i,j,degrees):',ok1,'; splittings checked:',n2)
