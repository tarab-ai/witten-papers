# Lemma 6.8 and Section 7: tests on examples
import numpy as np, sympy as sp
from math import pi,sqrt
from fractions import Fraction as Fr
n=7
def cubic(R):
    N=R.shape[0]; H=R.reshape(N*N,N*N); M=R.transpose(0,2,1,3).reshape(N*N,N*N); return np.trace(H@H@H)+4*np.trace(M@M@M)
# (1) Eguchi-Hanson x R^3: |Rm|^2 = 384 a^8/rho^12 (a = 1). At the bolt grad Rm = 0 (proved below by the number itself): -<Lap Rm,Rm> = -1/2 Lap|Rm|^2
r=sp.symbols('r',positive=True); f=384/r**12; Lap=sp.simplify(sp.diff(r**3*(1-1/r**4)*sp.diff(f,r),r)/r**3)
val=-Lap.subs(r,1)/2; print('EH at the bolt: -1/2 Lap|Rm|^2 =',val,'  divided by |Rm|^3 =',sp.nsimplify(sp.simplify(val/384**sp.Rational(3,2))),float(val)/384**1.5)
# algebraic side: anti-self-dual type D tensor, W^- = c diag(2,-1,-1) on Lambda^2_-
E=np.zeros((3,4,4)); 
for a,(i,j,k,l) in enumerate(((0,1,2,3),(0,2,3,1),(0,3,1,2))): E[a,i,j]=1;E[a,j,i]=-1;E[a,k,l]=-1;E[a,l,k]=1
W=sum(c*np.einsum('ij,kl->ijkl',E[a],E[a]) for a,c in enumerate((2.,-1.,-1.))); 
for sgn in (1,-1):
    X=sgn*W/np.linalg.norm(W); print('type D tensor, sign',sgn,': Bianchi/Ricci',np.abs(X+X.transpose(0,2,3,1)+X.transpose(0,3,1,2)).max(),np.abs(np.einsum('iaib',X)).max(),' cubic/|R|^3 =',cubic(X),' sqrt(3/2) =',sqrt(1.5))
rho=sp.symbols('rho',positive=True)
print('|grad Rm|^2 on EH = 1/2 Lap|Rm|^2 + cubic, with cubic = sqrt(3/2)|Rm|^3:',sp.factor(sp.simplify(Lap/2+sp.sqrt(sp.Rational(3,2))*f**sp.Rational(3,2))))
# (2) nearly Kaehler homogeneous spaces: full curvature, |Rm| of the cone at distance 1, volume by an independent way
def br(A,B): return A@B-B@A
def space(name,h,m,scale_vol):
    ip=lambda A,B: -np.trace(A@B).real
    def gs(L,o0=()):
        o=[]
        for A in L:
            A=A.astype(complex)
            for B in list(o0)+o: A=A-ip(A,B)*B
            nn=ip(A,A)
            if nn>1e-10: o.append(A/sqrt(nn))
        return o
    H=gs(h); M=gs(m,H); N=len(M)
    pm=lambda A: sum(ip(A,e)*e for e in M); ph=lambda A: sum(ip(A,e)*e for e in H)
    Rm=np.zeros((N,)*4)
    for i in range(N):
        for j in range(N):
            b=br(M[i],M[j]); bm,bh=pm(b),ph(b)
            for k in range(N):
                Z=M[k]; V=.25*pm(br(M[i],pm(br(M[j],Z))))-.25*pm(br(M[j],pm(br(M[i],Z))))-.5*pm(br(bm,Z))-br(bh,Z)
                for l in range(N): Rm[i,j,l,k]=ip(V,M[l])           # sphere: R_ijij > 0
    Ric=np.einsum('iaib->ab',Rm); E=Ric[0,0]; assert np.allclose(Ric,E*np.eye(N)); c=E/5     # g_Ric5 = c g ; Rm in orthonormal frame scales by 1/c
    I=np.eye(N); C=Rm/c-(np.einsum('ik,jl->ijkl',I,I)-np.einsum('il,jk->ijkl',I,I)); K=sqrt((C**2).sum())
    print('%-9s E=%.5f  |Rm_cone| at rho=1: K=%.5f  cubic/K^3=%.5f  (lower bound for K: 6/3.3272=%.4f, with sqrt(3/2): %.4f)  need cubic/K^3*K>=6: %.4f'%(name,E,K,cubic(C)/K**3,6/3.3271493,6/sqrt(1.5),cubic(C)/K**2)); return c,N,K
def blk(*B):
    k=sum(b.shape[0] for b in B); A=np.zeros((k,k),complex); p=0
    for b in B: A[p:p+b.shape[0],p:p+b.shape[0]]=b; p+=b.shape[0]
    return A
s=[np.array([[0,1j],[1j,0]]),np.array([[0,1],[-1,0]],complex),np.array([[1j,0],[0,-1j]])]; O=np.zeros((2,2))
c,N,K=space('S3xS3',[blk(x,x,x) for x in s],[blk(x,O,O) for x in s]+[blk(O,x,O) for x in s],None)
# volume of SU(2)^3/diag directly: (g1,g2) -> [g1,g2,1]; metric at 1 = |projection of (X,Y,0) off the diagonal|^2 = 2/3(|X|^2+|Y|^2-<X,Y>) with -tr; unit S^3 basis has -tr = 2
g=np.kron(np.array([[2/3,-1/3],[-1/3,2/3]])*2,np.eye(3)); vol=(2*pi**2)**2*sqrt(np.linalg.det(g))*c**3; print('  S3xS3: vol(Z)/vol(S^6) =',vol/(16*pi**3/15),' (closed form 10*sqrt(3)*...?) ratio^2 =',(vol/(16*pi**3/15))**2)
def Eij(i,j,c): A=np.zeros((3,3),complex); A[i,j]=c; A[j,i]=-np.conj(c); return A
space('SU3/T2',[np.diag([1j,-1j,0]),np.diag([0,1j,-1j])],[Eij(i,j,c) for i,j in((0,1),(0,2),(1,2)) for c in(1,1j)],None)
bl=lambda a,b,c,d: np.block([[a,b],[c,d]]); I2=np.eye(2)
space('CP3',[bl(x,O,O,O) for x in s]+[bl(O,O,O,s[2])],[bl(O,O,O,x) for x in s]+[bl(O,x,x,O) for x in s]+[bl(O,I2,-I2,O)],None)
print('  CP3 through the twistor fibration: E=12-4t=4/t+4t at t=1/2: 10; vol=pi^3/12; ratio =',Fr(8,12)*Fr(15,16),';  SU3/T2: base CP^2 has 3/4 of the volume of S^4(1/2):',Fr(5,8)*Fr(3,4))
# (3) Section 5: injectivity radius of the flat torus with m = 8.4565, V = omega
om=16*pi**3/105
for nm,mn,vol,mn_dual in (('R^7/E7 (minimum 2, covolume sqrt2)',2,sqrt(2),1.5),('R^7/E7* (minimum 3/2, covolume 1/sqrt2)',1.5,1/sqrt(2),2)):
    print(nm,': inj at V=omega =',sqrt(mn)/2*(om/vol)**(1/7),'  m =',2*pi*sqrt(mn_dual)*vol**(1/7))
print('bound for Lambda=0: 2^(-1/2)(9/2)^(1/7) =',4.5**(1/7)/sqrt(2))
# (4) heat coefficients for Ric = 0: (2|R|^2 tr1 + 30 tr Omega^2)/360
print('functions',Fr(2,360),' 1-forms',Fr(2*7-30,360),' spinors',Fr(2*8-30,360),' 7560*11/7 =',7560*11/7,'; Gray-Vanhecke 360*9*11/3 =',360*9*11/3)
# (5) no non-zero element of g2 has the form nu^u: |P7(nu^u)|^2/|nu^u|^2
ph=np.zeros((7,7,7))
import itertools
for a,b,c,sg in [(1,2,3,1),(1,4,5,1),(1,6,7,1),(2,4,6,1),(2,5,7,-1),(3,4,7,-1),(3,5,6,-1)]:
    for p in itertools.permutations(range(3)):
        t=(a-1,b-1,c-1); ph[t[p[0]],t[p[1]],t[p[2]]]=sg*np.linalg.det(np.eye(3)[list(p)])
P7=np.einsum('ijm,klm->ijkl',ph,ph)/6; w=np.zeros((7,7)); w[0,3]=1; w[3,0]=-1; q=np.einsum('ijkl,kl->ij',P7,w); print('P7(nu^u) norm ratio:',(q**2).sum()/(w**2).sum())
