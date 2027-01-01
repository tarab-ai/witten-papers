"""Pure mathematics (spectral geometry). Second method for the winners of su2_pairs.py and su2_twisted.py: explicit representation
matrices of the generators and null spaces (no characters).  Also closed forms, homogeneous spaces, S^7/G, and two bounds."""
import numpy as np, math
from scipy.linalg import expm, null_space
pi=math.pi
def rep(k,q):                       # spin k/2 matrix of the unit quaternion q
    j=k/2;m=np.arange(j,-j-1,-1);Jp=np.diag(np.sqrt(j*(j+1)-m[1:]*(m[1:]+1)),1).astype(complex) if k else np.zeros((1,1),complex)
    J=[(Jp+Jp.T)/2,(Jp-Jp.T)/2j,np.diag(m).astype(complex)]; a=math.acos(max(-1,min(1,q[0]))); n=np.array(q[1:]); r=np.linalg.norm(n)
    return np.eye(k+1,dtype=complex)*(1 if q[0]>0 else (-1)**k) if r<1e-12 else expm(-2j*a*sum(x/r*A for x,A in zip(n,J)))
one=(1,0,0,0);i=(0,1,0,0);j=(0,0,1,0);w=(.5,.5,.5,.5);o=(2**-.5,2**-.5,0,0)
def phases(k,l,K,g):                # phases (as fractions of a turn) of g on the K-fixed vectors of V_k x V_l
    R=lambda p:np.kron(rep(k,p[0]),rep(l,p[1])); d=(k+1)*(l+1)
    N=null_space(np.vstack([R(p)-np.eye(d) for p in K]),rcond=1e-9)
    if N.shape[1]==0: return []
    return sorted(set(np.round(np.angle(np.linalg.eigvals(N.conj().T@R(g)@N))/(2*pi),6)%1))
def lam1(K,g,s,t,two,lim):          # all eigenvalues below lim
    ev=[]
    for k in range(0,int(math.sqrt(lim+1))+1):
        for l in range(0,int(s*math.sqrt(lim+1/s**2)+1)+1) if two else [0]:
            b=k*(k+2)+l*(l+2)/s**2
            if b>lim+1e-9: continue
            for f in phases(k,l,K,g):
                for n in range(-6,7):
                    e=b+(2*pi*(n+f)/t)**2
                    if 1e-9<e<=lim+1e-6: ev.append(round(e,6))
    return sorted(set(ev))[:4]
K=[(i,one),(j,one),(one,i),(one,j)]
t=2*pi/math.sqrt(216); L=lam1(K,(w,w),1,t,True,60); V=4*pi**4/64*t
print('n=7 (S3xS3xR)/<Q8xQ8,(w,w,t)>: eigenvalues',L,' m =',math.sqrt(L[0])*V**(1/7),' closed form 48^(1/2)(pi^4/16*2pi/216^(1/2))^(1/7) =',48**.5*(pi**4/16*2*pi/216**.5)**(1/7))
winv=(.5,-.5,-.5,-.5); print('   with (w,w^-1,t):',lam1(K,(w,winv),1,t,True,60)[:2])
S6=[(k*(k+2)+l*(l+2),k,l) for k in range(8) for l in range(8) if 0<k*(k+2)+l*(l+2)<=48 and 0.0 in phases(k,l,K,(w,w))]
print('n=6 (S3xS3)/G192: ',sorted(S6)[:4],' lambda1 V^(1/3) =',48*(4*pi**4/192)**(1/3))
t=pi/math.sqrt(32);L=lam1([(i,one),(j,one),(w,one)],(o,one),1,t,False,100);V=2*pi**2/24*t
print('n=4 (S3xR)/<2T,(o,t)>: eigenvalues',L,' m =',math.sqrt(L[0])*V**.25)
print('\nhomogeneous and symmetric spaces: name, n, lambda1, V, m')
def row(nm,n,l,V): print(f'  {nm:28s} n={n} {l:8.4f} {V:12.5f}  lambda V^(2/n)={l*V**(2/n):9.4f}  m={math.sqrt(l)*V**(1/n):.4f}')
sv=lambda n:2*pi**((n+1)/2)/math.gamma((n+1)/2)
for n in (2,3,4,7): row(f'S^{n}',n,n,sv(n)); row(f'RP^{n}',n,2*(n+1),sv(n)/2)
row('CP^2',4,12,pi**2/2); row('S^2xS^2',4,2,16*pi**2); row('CP^3',6,16,pi**3/6)
su3=16*3**.5*pi**5                  # vol SU(3), metric tr X*X; checked by the fibration SU(2)->SU(3)->S^5
print('  vol SU(3): ',su3,' fibration:',2**.5*4*pi**2*pi**3*4*6**.5/2)
for k,l in ((1,1),(1,0),(1,2),(2,3)):
    c=min(2*((p*p+q*q+p*q)/3+p+q) for p in range(5) for q in range(5) if p+q and (lambda W:any(abs(x)<1e-9 for x in W))(
        [a*k+b*l-(p+2*q-a-b)*(k+l) for a,b in __import__('itertools').product(range(p+2*q+1),repeat=2) if a+b<=p+2*q and max(a,b,p+2*q-a-b)<=p+q]))
    row(f'SU(3)/U(1)_{k},{l} normal',7,c,su3/(2*pi*math.sqrt(k*k+l*l+(k+l)**2)))
row('V_5,2 = SO(5)/SO(3) normal',7,4,sv(4)*sv(3)); row('V_5,2 / +-1',7,6,sv(4)*sv(3)/2)
row('quintic, Fermat (literature)',6,41.1,1); row('T^4/Z2 with D4 (K3 limit)',4,4*pi**2*2**.5,.5)
# S^7/G40, G40 = <A,B | A^5=B^8=1, BAB^-1=A^2>, irreducible of degree 4, free
z=np.exp(2j*pi/5);A=np.diag([z,z**2,z**4,z**3]);B=np.zeros((4,4),complex)
for r in range(4): B[r,(r+1)%4]=1
B[3,0]=-1; Gs=[np.linalg.matrix_power(A,a)@np.linalg.matrix_power(B,b) for a in range(5) for b in range(8)]
free=min(abs(np.linalg.det(np.eye(4)-g)) for g in Gs[1:]); H=[]
for k in range(1,9):
    tot=0
    for g in Gs:                    # coefficient of x^k in (1-x^2)/|det(1-xg)|^2
        c=np.convolve(np.poly(g),np.poly(g.conj()));s=[1+0j]
        for m in range(1,k+1): s.append(-sum(c[q]*s[m-q] for q in range(1,min(8,m)+1)))
        tot+=s[k]-(s[k-2] if k>1 else 0)
    H.append(round((tot/40).real,6))
k=next(a+1 for a,h in enumerate(H) if h>.5); print('  G40 distinct elements',len({tuple(np.round(g.ravel(),6)+0) for g in Gs}),' min|det(1-g)|',round(free,4),' invariants by degree',H); row('S^7/G40',7,k*(k+6),sv(7)/40)
print('  bound S^7/G, G irreducible, |G|>=17, lambda1<=40: m <=',40**.5*(sv(7)/17)**(1/7))
print('\nproducts: K3 x T^3 with any Ricci-flat K3: m <=',(7.654388719**4*2**.5*(2*pi)**3)**(1/7),';  Kummer limit:',((4*pi**2)**2*2**.5*(2*pi)**3)**(1/7))
h=(2*pi)**4*2                       # D4: m^4
f=lambda l1,K:(2*pi**2/K*l1**1.5*h)**(1/7)
print('(S^3xR^4)/G\', G\' in SU(2)xR^4: 2I',f(168,120),' 2O',f(80,24),' 2T',f(48,8),' 2D_n, n>=3',f(24,3),' U(1)',f(8,1),' Q8 with K=C4',f(24,4),' Q8, K=+-1 refined',max((l**1.5/max(1,4*(1-8/l)**2) for l in np.linspace(8,24,4001)))**(1/7)*(2*pi**2*16*pi**4)**(1/7))
print('n=2: 8pi, 12pi, 4pi^2 (flat Klein bottle), 8pi^2/sqrt3 =',8*pi,12*pi,4*pi**2,8*pi**2/3**.5)
kb=max((min(4*pi**2*(m*m/a**2+n*n) for m in range(6) for n in range(6) if (m or n) and (n or m%2==0))*a/2,a) for a in np.linspace(.5,6,5501)); print('  flat Klein bottle, scan over the shape a/b:',kb)
