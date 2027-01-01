# Density theta = vol(Z)/vol(S^6) of the homogeneous nearly Kaehler cones (Ric_Z = 5), and m*.theta^{1/7}
import numpy as np
from math import pi, factorial, gamma, sqrt
def ricci_vol(basis_h, basis_m, inner):
    # normal homogeneous metric: Ric(X,X)=1/4 sum|[X,e_i]_m|^2 + sum|[X,e_i]_h|^2 for e_i orthonormal in m
    br=lambda A,B:[a@b-b@a for a,b in zip(A,B)]
    out=[]
    for X in basis_m:
        s=0
        for E in basis_m:
            C=br(X,E); s+=.25*sum(inner(C,Y)**2 for Y in basis_m)+sum(inner(C,Y)**2 for Y in basis_h)
        out.append(s)
    return np.array(out)
def gs(L,inner):
    o=[]
    for A in L:
        A=[a.astype(complex) for a in A]
        for B in o: 
            c=inner(A,B); A=[a-c*b for a,b in zip(A,B)]
        nn=inner(A,A)
        if nn>1e-10: o.append([a/sqrt(nn) for a in A])
    return o
ip=lambda A,B: -sum(np.trace(a@b).real for a,b in zip(A,B))
S6=16*pi**3/15; ms=8.72345878
volSU=lambda n: sqrt(n)*(2*pi)**((n-1)*(n+2)/2)/np.prod([factorial(k) for k in range(1,n)])   # metric -tr
s=[np.array([[0,1j],[1j,0]]),np.array([[0,1],[-1,0]],complex),np.array([[1j,0],[0,-1j]])]; Z=np.zeros((2,2),complex)
def report(name,h,allb,volG,volH):
    H=gs(h,ip); full=gs(H+allb,ip); M=full[len(H):]
    r=ricci_vol(H,M,ip); E=r.mean(); vol=volG/volH*(E/5)**3
    print('%-14s dim %d  Ric spread %.1e  E=%.6f  theta=%.8f  m*theta^(1/7)=%.4f'%(name,len(M),np.ptp(r),E,vol/S6,ms*(vol/S6)**(1/7)))
    return vol/S6
# SU(2)^3/diag
h=[[x,x,x] for x in s]; b=[[x,Z,Z] for x in s]+[[Z,x,Z] for x in s]+[[Z,Z,x] for x in s]
t1=report('S3xS3',h,b,volSU(2)**3,volSU(2)*3**1.5)
# SU(3)/T^2
def Eij(i,j,c): 
    A=np.zeros((3,3),complex); A[i,j]=c; A[j,i]=-np.conj(c); return A
D1=np.diag([1j,-1j,0]); D2=np.diag([0,1j,-1j]); D3=np.diag([1j,1j,-2j])
T=[[D1],[D2]]; B=[[Eij(i,j,c)] for i,j in((0,1),(0,2),(1,2)) for c in(1,1j)]
areaT=(2*pi)**2*sqrt(np.linalg.det(np.array([[2,-1],[-1,2.]])))
t2=report('SU(3)/T2',T,T+B,volSU(3),areaT)
# Sp(2)/(Sp(1)U(1)) as 4x4 complex matrices; Vol(Sp(2)) from Sp(2)/Sp(1) = S^7
def q(M):  # 2x2 quaternionic matrix [[a,b],[-b*,d]] given by complex blocks
    return M
bl=lambda a,b,c,d: np.block([[a,b],[c,d]])
I2=np.eye(2)
sp1a=[[bl(x,Z,Z,Z)] for x in s]; sp1b=[[bl(Z,Z,Z,x)] for x in s]
off=[[bl(Z,x,x,Z)] for x in s]+[[bl(Z,I2,-I2,Z)]]
# volume of Sp(2) with -tr: Macdonald formula via S^7 fibration: metric on Sp(2)/Sp(1): imaginary part length^2 = 2|x|^2, off-diagonal length^2 = 4|y|^2
# S^7 with scaled round metric: vertical directions (3) scaled by 2, horizontal (4) by 4 (squares)
volS7=pi**4/3; volSp2=volSU(2)*volS7*2**1.5*4**2
t3=report('CP3',sp1a+[sp1b[2]],sp1a+sp1b+off,volSp2,volSU(2)*2*pi*sqrt(2))
print('check round S^6 as G2/SU(3) not done; conifold line: 16/27 ->',ms*(16/27)**(1/7),' ADE order 2 ->',ms*.5**(1/7))
