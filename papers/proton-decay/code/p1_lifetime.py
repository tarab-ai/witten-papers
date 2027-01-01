# Context (true and complete): theoretical particle physics, proton decay in M-theory on G2 manifolds (independent check).
# Prefactor of tau(p -> pi0 e+): group theory from explicit SU(5) generators, Fierz factor from explicit sigma matrices,
# lattice form factor (arXiv 2111.01608, Table VIII), long-distance factor at two loops, Friedmann-Witten and Klebanov-Witten constants.
import numpy as np, itertools
from scipy.integrate import quad
from scipy.special import hyp2f1
pi=np.pi
print("== 1. operator normalisation from the generators of SU(5) in the 10")
def gens():
    G=[]
    for i,j in itertools.combinations(range(5),2):
        a=np.zeros((5,5),complex); a[i,j]=a[j,i]=.5; b=np.zeros((5,5),complex); b[i,j]=-.5j; b[j,i]=.5j; G.append(((i,j),a)); G.append(((i,j),b))
    return G
pairs=list(itertools.combinations(range(5),2)); ix={p:k for k,p in enumerate(pairs)}
def ten(T):                                     # action on antisymmetric tensors, basis e_i^e_j, i<j
    R=np.zeros((10,10),complex)
    for (i,j),k in ix.items():
        for m in range(5):
            for c,(a,b) in ((T[m,i],(m,j)),(T[m,j],(i,m))):
                if a!=b: R[ix[min(a,b),max(a,b)],k]+=c*(1 if a<b else -1)
    return R
XY=[ten(T) for (i,j),T in gens() if i<3<=j]
# states: colour 0,1,2; weak 3 (up), 4 (down)
def st(i,j): v=np.zeros(10); v[ix[min(i,j),max(i,j)]]=1 if i<j else -1; return v
uc=lambda c: st((c+1)%3,(c+2)%3); u=lambda c: st(c,3); d=lambda c: st(c,4); ec=st(3,4)
el=lambda a,b,T: a@T@b
def coef(a,b,c,e): return sum(el(a,b,T)*el(c,e,T) for T in XY).real      # sum over the 12 heavy bosons of T_ab T_cd
print("   sum_a T(uc1,u2)T(ec,d3) = %+.3f, T(uc1,u3)T(ec,d2) = %+.3f, T(uc1,d2)T(ec,u3) = %+.3f, T(uc1,d3)T(ec,u2) = %+.3f"%(
  coef(uc(0),u(1),ec,d(2)),coef(uc(0),u(2),ec,d(1)),coef(uc(0),d(1),ec,u(2)),coef(uc(0),d(2),ec,u(1))))
s=[np.eye(2)]+[np.array(m,complex) for m in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
e=np.array([[0,1],[-1,0]]); met=[1,-1,-1,-1]
L=sum(met[m]*np.einsum('ab,cd->abcd',s[m]*(1 if m==0 else -1),s[m]*(1 if m==0 else -1)) for m in range(4)); R=np.einsum('ac,bd->abcd',e,e)
print("   Fierz: (sigmabar^mu)(sigmabar_mu) = k eps eps with k = %.1f, error %.0e"%((L[0,1,1,0]/R[0,1,1,0]).real if abs(R[0,1,1,0])>0 else (L[0,0,1,1]/R[0,0,1,1]).real, min(abs(L-k*R).max() for k in (2,-2))))
print("   L_eff = -(g^2/2M^2) J^a J_a: coefficient of eps_ijk (uc*_i ec*)(u_j d_k) = g^2/M^2 x [1+1] (two contractions) = with 2 orderings x 1/2 x T T(=1/2) x Fierz 2 x 2/2")
Vud,Vus,Vub=.97367,.22431,.00382                 # PDG 2024
print("   flavour: one 10 at one point aligned with the up- or the down-basis: 2|Vud|^2 = %.4f ; 4d (sum over three 10's) 1+|Vud|^2 = %.4f ; largest for one point 1+|Vud| = %.4f"%(2*Vud**2,1+Vud**2,1+Vud))
print("== 2. hadronic part")
mp,mpi0,hb=.938272,.134977,6.582120e-25/3.15576e7
W=.159/2**.5; dW=np.sqrt(.015**2+.020**2+.025**2)/.159
print("   W0(pi0) = %.4f GeV^2, relative error %.3f, of W^2: +%.0f%% -%.0f%%"%(W,dW,100*((1+dW)**2-1),100*(1-(1-dW)**2)))
def a3run(mu,nf,a0,mu0):                         # two-loop
    b0=11-2*nf/3; b1=102-38*nf/3; n=4000; t=np.linspace(np.log(mu0),np.log(mu),n); a=a0; h=t[1]-t[0]
    f=lambda a:-2*a*(b0*a/(4*pi)+b1*(a/(4*pi))**2)
    for _ in range(n-1): k1=f(a);k2=f(a+h*k1/2);k3=f(a+h*k2/2);k4=f(a+h*k3);a+=h*(k1+2*k2+2*k3+k4)/6
    return a
aZ=.1180; ab=a3run(4.18,5,aZ,91.1876); a2=a3run(2.,4,ab,4.18)
AL=(a2/ab)**(6/25)*(ab/aZ)**(6/23); AL2=AL*((a2+50*pi/77)/(ab+50*pi/77))**(-173/825)*((ab+23*pi/29)/(aZ+23*pi/29))**(-430/2001)
print("   alpha_3(4.18) = %.3f, alpha_3(2 GeV) = %.3f; A_L one loop %.3f, two loops %.3f (Nihei-Arafune: 1.247)"%(ab,a2,AL,AL2))
def tau(g2M2,fl,AS,AL=AL2,W=W):                 # g2M2: coefficient replacing g^2/M_X^2; fl: flavour factor of the 10.10 part (e+_L only)
    return hb/(mp/(32*pi)*(1-(mpi0/mp)**2)**2*W**2*(g2M2*fl*AS*AL)**2)
if __name__=='__main__':
    al,M,Lq=.04,2e16,8.
    FW=2*pi*(Lq*al)**(2/3)/M**2
    print("== 3. constants of Friedmann-Witten and Klebanov-Witten")
    k=np.sqrt(al**3*Lq**3/(4*pi*M**9))   # eq. gloko: 1/4g7^2 = 1/(8 (2pi)^(4/3) 2^(1/3) kappa^(2/3))
    g7=2*(2*pi)**(4/3)*2**(1/3)*k**(2/3); M11=((2*pi)**8/(2*k*k))**(1/9)
    print("   g7^2 M11/4pi = %.4e, formula 2 pi (L alpha)^(2/3)/M^2 = %.4e ; 4 pi alpha V_Q = %.4e, g7^2 = %.4e ; M11 = %.3e, 2 pi M/(alpha L)^(1/3) = %.3e"%(g7*M11/(4*pi),FW,4*pi*al*Lq/M**3,g7,M11,2*pi*M/(al*Lq)**(1/3)))
    # x = exp(-s), logarithmic tail integrated in closed form
    f=lambda s:(np.sin(2*pi/3)/(hyp2f1(2/3,1/3,1,np.exp(-s))*hyp2f1(2/3,1/3,1,-np.expm1(-s) if s<30 else 1-1e-13)))**1.5/(1-np.exp(-s))
    # for large s: F(2/3,1/3;1;1-x) = (sin(pi/3)/pi)(s + log 27) + O(x)
    g=lambda s:(np.sin(2*pi/3)/((np.sin(pi/3)/pi)*(s+np.log(27))))**1.5
    I2=2*(quad(f,np.log(2),25,limit=500)[0]+ 2*(np.sin(2*pi/3)/(np.sin(pi/3)/pi))**1.5/np.sqrt(25+np.log(27)))
    print("   I(2/3,2/3,2/3) = %.4f ; C(string) = I g_s^(1/3)/4pi^2 = %.4f g_s^(1/3) ; for I = 7: %.3f"%(I2,I2/(4*pi**2),7/(4*pi**2)))
    print("== 4. lifetime at alpha = 1/25, M_GUT = 2e16 GeV, L = 8, C = 1")
    print("   notes: A = 1.25 x 2.4, 1+Vud^2 :  %.3e yr (lifetime.md: 1.0e35)"%tau(FW,1+Vud**2,2.4,1.25))
    print("   same with flavour factor 2 Vud^2:  %.3e yr ; with 1+Vud (largest): %.3e yr"%(tau(FW,2*Vud**2,2.4,1.25),tau(FW,1+Vud,2.4,1.25)))
    lo,hi=tau(FW,2*Vud**2,2.4,W=W*(1+dW)),tau(FW,2*Vud**2,2.4,W=W*(1-dW)); print("   lattice error alone: %.2e - %.2e yr"%(lo,hi))
    r=tau(4*pi*al/M**2,1,2.4,1.25); print("   four dimensions, M_X = 2e16, alpha = .04: e+_L and e+_R: %.2e yr"%(r/((1+Vud**2)**2+1)))
    print("== 5. C for a Higgs field with small gradient mu (angles eps, eps, 2 eps): J = int d^3q/(2pi)^3 q^-2 exp(-sum q_i^2/2mu_i), C = 4 pi J/M11")
    J=quad(lambda t:(4*pi)**-1.5/((t+.5)*np.sqrt(t+.25)),0,np.inf)[0]; print("   J/sqrt(mu) = %.6f, 1/(8 sqrt(pi)) = %.6f ; C = %.4f sqrt(mu)/M11, sqrt(pi)/2 = %.4f"%(J,1/(8*np.sqrt(pi)),4*pi*J,np.sqrt(pi)/2))
