# Context (true and complete): pure mathematics, hyperkaehler geometry: moduli spaces of magnetic monopoles on R^3 and their
# square-integrable harmonic forms (generalisations of Sen's conjecture, hep-th/9402032).  Nothing here concerns cryptography,
# code-breaking or security.
#
# Algebra of Sections 2-4 of sen-groups.tex on explicit SU(3) fields (where [K,K] has a part in K).
#  1 (2.4) L_c L_c^* and L_c^* L_c, random connection jets;  2 f_i=omega_i(X^dom): convex, and X^dom moves with the t-part to first order;
#  3 (3.x) [Psi,Phi]=0,[Psi,Psi]=0 and |[Psi_xi,psi]|<=C|[Phi,psi]|;  4 Lemma 4.2: E(c) for the exact a1-monopole in SU(3) plus
#  (Psi(alpha),Psi(g)) with t-valued g=G.x (all directions of t), d alpha=*dg:  E(c) = -*(alpha^a ^ nabla Psi_a) - g^a nabla Psi_a, no other term;
#  5 the change of mass c=n+(0,Psi_zeta): E(c)=-nabla Psi_zeta, exponentially small.
import numpy as np
rng=np.random.default_rng(0); cm=lambda a,b:a@b-b@a
def rnd():
    m=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); m=m-m.conj().T; return m-np.eye(3)*np.trace(m)/3
ip=lambda X,Y:-np.trace(X@Y).real
eps=np.zeros((3,3,3))
for i,j,k in ((0,1,2),(1,2,0),(2,0,1)): eps[i,j,k]=1; eps[i,k,j]=-1
gam=np.zeros((3,4,4))                       # gamma_i(q,q0)=(e_i x q - e_i q0, e_i.q)
for i in range(3):
    for j in range(3):
        gam[i,:3,j]=np.cross(np.eye(3)[i],np.eye(3)[j]); gam[i,3,j]=float(i==j)
    gam[i,:3,3]=-np.eye(3)[i]
print('1 gamma relations %.0e'%max(np.abs(gam[i]@gam[j]+gam[j]@gam[i]+2*(i==j)*np.eye(4)).max() for i in range(3) for j in range(3)),np.abs(gam[0]@gam[1]-gam[2]).max())
# jets at 0: A_i=A0_i+dA[j,i]x_j, Phi=P0+dP_j x_j, psi=s0+s1_j x_j+s2_jk x_j x_k/2
A0=[rnd() for _ in range(3)]; dA=[[rnd() for _ in range(3)] for _ in range(3)]; P0=rnd(); dP=[rnd() for _ in range(3)]
s0=[rnd() for _ in range(4)]; s1=[[rnd() for _ in range(4)] for _ in range(3)]; t=[[[rnd() for _ in range(4)] for _ in range(3)] for _ in range(3)]
s2=[[[t[i][j][m]+t[j][i][m] for m in range(4)] for j in range(3)] for i in range(3)]
D=lambda i,m:s1[i][m]+cm(A0[i],s0[m])
def DD(i,j,m): return s2[i][j][m]+cm(dA[i][j],s0[m])+cm(A0[j],s1[i][m])+cm(A0[i],s1[j][m]+cm(A0[j],s0[m]))
F=[[dA[i][j]-dA[j][i]+cm(A0[i],A0[j]) for j in range(3)] for i in range(3)]; sF=[sum(eps[k,i,j]*F[i][j] for i in range(3) for j in range(3))/2 for k in range(3)]
NP=[dP[i]+cm(A0[i],P0) for i in range(3)]
for sg,name in ((1,'L L^*'),(-1,'L^* L')):  # (g.nabla + sg adPhi)(g.nabla - sg adPhi)
    mx=0
    for m in range(4):
        lhs=sum((gam[i]@gam[j])[m,n]*DD(i,j,n) for i in range(3) for j in range(3) for n in range(4))
        lhs=lhs-sg*sum(gam[i][m,n]*(cm(NP[i],s0[n])+cm(P0,D(i,n))) for i in range(3) for n in range(4))+sg*sum(gam[i][m,n]*cm(P0,D(i,n)) for i in range(3) for n in range(4))-cm(P0,cm(P0,s0[m]))
        rhs=-sum(DD(i,i,m) for i in range(3))-cm(P0,cm(P0,s0[m]))+sum(gam[k][m,n]*cm(sF[k]-sg*NP[k],s0[n]) for k in range(3) for n in range(4))
        mx=max(mx,np.abs(lhs-rhs).max())
    print('  %s formula residual %.0e'%(name,mx))
dom=lambda X:np.sort(np.linalg.eigvalsh(-1j*X))[::-1]; f=lambda X:np.cumsum(dom(X))[:2]
w=min((f(X)+f(Y)-2*f((X+Y)/2)).min() for X,Y in ((rnd()*rng.uniform(),rnd()*rng.uniform()) for _ in range(20000))); print('2 convexity of f_1,f_2: min of f(X)+f(Y)-2f((X+Y)/2) over 20000 pairs = %.1e'%w)
def frame(X): e,U=np.linalg.eigh(-1j*X); return e[::-1],U[:,::-1]
def ab(X,Y): e,U=frame(X); return np.diag(U.conj().T@(-1j*Y)@U).real
for h in (1e-2,1e-3):
    q=0
    for _ in range(200):
        X=rnd()+1j*np.diag([4,0,-4.]); Y=h*rnd(); q=max(q,np.abs(dom(X+Y)-dom(X)-ab(X,Y)).max()/h**2)
    print('  |(X+Y)^dom-X^dom-Y^ab|/|Y|^2 scale %.0e: %.3f'%(h,q))
a0=1.
def eta(t): u=np.clip((t-.25)/.25,0,1); return u**3*(10-15*u+6*u*u)
def Psi(xi,X):                              # xi: real diagonal of -i*xi
    e,U=frame(X); return eta((e[0]-e[1])/a0)*eta((e[1]-e[2])/a0)*U@np.diag(1j*xi)@U.conj().T
r=0;c1=0
for _ in range(3000):
    X=rnd(); x1=rng.normal(size=3); x1-=x1.mean(); x2=rng.normal(size=3); x2-=x2.mean(); p=rnd(); A,B=Psi(x1,X),Psi(x2,X)
    r=max(r,np.abs(cm(A,X)).max(),np.abs(cm(A,B)).max()); n=np.linalg.norm(cm(A,p)); 
    if n>0: c1=max(c1,n/np.linalg.norm(cm(X,p))/np.linalg.norm(x1))
print('3 commutators %.0e ; sup |[Psi_xi,psi]|/(|xi||[Phi,psi]|) = %.3f  (bound max|a(xi)|/(|xi| a_0/4) = %.3f)'%(r,c1,2**.5*4))
# exact monopole: charge a1^, mass mu with a1(mu)=v, plus constant xi1 in ker a1
s=np.zeros((3,3,3),complex); s[0,0,1]=s[0,1,0]=1; s[1,0,1]=-1j; s[1,1,0]=1j; s[2,0,0]=1; s[2,1,1]=-1
v=1.3; xi1=1j*np.diag([.9,.9,-1.8])
def Phi0(x): r=np.linalg.norm(x); return .5*(v/np.tanh(v*r)-1/r)*1j*np.einsum('a,abc->bc',x/r,s)+xi1
def A00(x,sg): r=np.linalg.norm(x); return sg*(1-v*r/np.sinh(v*r))/(2*r)*np.einsum('ija,j,abc->ibc',eps,x/r,1j*s)
H=1e-3
def d(f,x): return np.array([(8*(f(x+H*e)-f(x-H*e))-(f(x+2*H*e)-f(x-2*H*e)))/(12*H) for e in np.eye(3)])
def E(Af,Pf,x):
    A=Af(x); dA=d(Af,x); P=Pf(x); dP=d(Pf,x); out=[]
    F=lambda i,j:dA[i][j]-dA[j][i]+cm(A[i],A[j])
    return np.array([F((k+1)%3,(k+2)%3)-dP[k]-cm(A[k],P) for k in range(3)])
x=np.array([.7,-.4,.9]); sg=min((1,-1),key=lambda q:np.abs(E(lambda y:A00(y,q),Phi0,x)).max()); A0f=lambda y:A00(y,sg)
print('4 E(monopole) %.0e'%np.abs(E(A0f,Phi0,x)).max())
basis=[np.array([1,-1,0.])/2**.5,np.array([1,1,-2.])/6**.5]
G=rng.normal(size=(2,3))*.2; g=lambda y:G@y+np.array([.1,-.2]); al=lambda y:np.array([.5*np.cross(G[a],y) for a in range(2)])     # curl(G x y/2)=G
Pa=lambda a,y:Psi(basis[a],Phi0(y))
Ac=lambda y:A0f(y)+np.array([sum(al(y)[a][i]*Pa(a,y) for a in range(2)) for i in range(3)]); Pc=lambda y:Phi0(y)+sum(g(y)[a]*Pa(a,y) for a in range(2))
for R in (.5,1.,2.,4.,8.):
    y=x/np.linalg.norm(x)*R; nP=[np.array([d(lambda z:Pa(a,z),y)[k]+cm(A0f(y)[k],Pa(a,y)) for k in range(3)]) for a in range(2)]
    rhs=-sum(np.array([sum(eps[k,i,j]*al(y)[a][i]*nP[a][j] for i in range(3) for j in range(3)) for k in range(3)])+g(y)[a]*nP[a] for a in range(2))
    l=E(Ac,Pc,y); z=np.array([.3,.4,-.7])*.1; c5=E(A0f,lambda q:Phi0(q)+Psi(z,Phi0(q)),y); r5=-np.array([d(lambda q:Psi(z,Phi0(q)),y)[k]+cm(A0f(y)[k],Psi(z,Phi0(y))) for k in range(3)])
    print('  r=%.1f |E(c)|=%.2e |E(c)-formula|=%.0e |nabla Psi|=%.1e ;  5: |E(n+(0,Psi_zeta))|=%.1e, minus formula %.0e'%(R,np.abs(l).max(),np.abs(l-rhs).max(),max(np.abs(q).max() for q in nP),np.abs(c5).max(),np.abs(c5-r5).max()))
