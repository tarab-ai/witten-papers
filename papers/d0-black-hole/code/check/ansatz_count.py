# Context (true and complete): pure mathematics and mathematical physics.
# Number of SO(9)-invariants in every slot of the ansatz of t_invariant.py (little group of the null momentum p of the particle): Weyl integration on a grid.
# Fields with dimension = number of "+" indices: G_{+ijk} (84, dim 1), psi_{+i} (128, dim 3/2), H_{+i+j} (44 + trace fixed by G.G, dim 2), nabla_+ (dim 1). Spinor eta: 16.
import numpy as np, itertools
n=44; th=2*np.pi*(np.arange(n)+.5)/n; X=np.exp(1j*np.array(np.meshgrid(*[th]*4,indexing='ij')).reshape(4,-1))
def powr(k): return X**k                                  # Adams operation: argument g^k
def V(k): z=powr(k); return 1+(z+1/z).sum(0)
def S(k):                                                  # spinor: product of 2cos(theta/2) ; real
    t=np.angle(X); return np.prod(2*np.cos(k*t/2),axis=0)   # single-valued only in even products
def lam3(k): a,b,c=V(k),V(2*k),V(3*k); return (a**3-3*a*b+2*c)/6
def sym2(k): return (V(k)**2+V(2*k))/2-1
v84,v44=lam3,sym2; v128=lambda k:V(k)*S(k)-S(k)
# Haar measure of SO(9): |prod (e^{i alpha/2}-e^{-i alpha/2})|^2 over positive roots / |W| ; |W|=2^4 4!
t=np.angle(X); m=np.ones(X.shape[1])
for i in range(4):
    m*=4*np.sin(t[i]/2)**2
    for j in range(i): m*=16*np.sin((t[i]-t[j])/2)**2*np.sin((t[i]+t[j])/2)**2
m/=m.sum(); I=lambda f:(f*m).sum().real
S2=lambda f:(f(1)**2+f(2))/2; A2=lambda f:(f(1)**2-f(2))/2
S4=lambda f:(f(1)**4+6*f(1)**2*f(2)+3*f(2)**2+8*f(1)*f(3)+6*f(4))/24; S3=lambda f:(f(1)**3+3*f(1)*f(2)+2*f(3))/6
print('dimensions at the identity: 84,44,128 ->',[round(I(abs(f(1))**2),6) for f in (v84,v44,v128)],'(norms, 1 = irreducible)')
# even products of spinors only
rows=[('H H',I(S2(v44))),('H (nabla G)',I(v44(1)*v84(1))),('nabla^2 H (linear)',I(v44(1))),('nablaG nablaG [and G nabla^2 G, equal up to a total derivative]',I(S2(v84))),
('H G G',I(v44(1)*S2(v84))),('G G nabla G: all / total derivatives G G G',I(S2(v84)*v84(1))),('G G G',I(S3(v84))),('G G G G',I(S4(v84))),
('psi nabla psi: all',I(v128(1)**2)),('psi psi antisymmetric (total derivative of psi psi)',I(A2(v128))),('G psi psi',I(A2(v128)*v84(1))),
('Z: eta H psi',I(S(1)*v128(1)*v44(1))),('Z: eta (nabla G) psi',I(S(1)*v128(1)*v84(1))),('Z: eta G G psi [G G symmetric]',I(S(1)*v128(1)*S2(v84))),('Z: eta (G.G) psi, eta nabla^2 psi, eta nabla psi G: eta psi',I(S(1)*v128(1))),('Z: eta G nabla psi',I(S(1)*v128(1)*v84(1)))]
for a,b in rows: print('%-75s %.6f'%(a,b))
