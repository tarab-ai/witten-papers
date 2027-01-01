# Context (true and complete): pure mathematics and mathematical physics.
# T-duality test of the winding loop. Background: 11d Kasner ds^2 = dr^2 + sum_i r^(2p_i) dx_i^2 (sum p = sum p^2 = 1, Ricci-flat), K = d_M + a d_y.
# IIA on T^9 with one RR field C_y(r): q_i = exponents of the string-frame metric in string proper distance, Q = (q_y, -q_i).
# O(9,9) contains the permutations of the nine numbers Q (pairs of T-dualities that map C_y to C_i). Invariants: S = sum Q, sum Q^2 = 1.
# Flat line z (p_z=0) <=> Q_y+3Q_z=(S+1)/2. Two geometries with the same set {Q} and different (y,z) must give
#   rho^(-n) * int_0^inf dz z^(sigma-1) f(z),  f(z) = density at r=1 with K=(1,z), rho = 1+p_M/2,
#   order 8 derivatives:  n=8,  sigma=-12/(S+1);  order 12 derivatives: n=12, sigma=-20/(S+1)   (Section 6 of the paper).
import numpy as np
from scipy.special import gamma
def exponents(Qy,Qrest):           # -> p_M, p_y, p_rest (order of Qrest), rho, S
    q=np.concatenate([[Qy],-np.asarray(Qrest,float)]); ph=(q.sum()-1)/2; pM=2*ph/(3-ph); rho=1+pM/2; p=rho*q-pM/2; S=Qy+np.sum(Qrest)
    assert abs(p.sum()+pM-1)<1e-9 and abs((p**2).sum()+pM**2-1)<1e-9,(p.sum()+pM,(p**2).sum()+pM**2); return pM,p[0],p[1:],rho,S
def solve(mult,Qz,branch=0,nz=1,split=None):
    """set {Q_y, Q_z x nz, Q_i x nz, u_k with multiplicities mult, offsets split}: Q_i=(Q_y+2Q_z)/3, flatness of z and norm 1. Returns (A,B) argument lists: (Q_y, rest)"""
    n=sum(mult); sp=np.zeros(len(mult)) if split is None else np.asarray(split,float)
    # unknown Q_y, u: linear: 2Q_y+6Q_z-1 = S ; quadratic norm
    def u(Qy): Qi=(Qy+2*Qz)/3; return (2*Qy+6*Qz-1-Qy-nz*Qz-nz*Qi-np.dot(mult,sp))/n
    f=lambda Qy:Qy**2+nz*Qz**2+nz*((Qy+2*Qz)/3)**2+np.dot(mult,(u(Qy)+sp)**2)-1
    c=f(0.);a=(f(1.)+f(-1.))/2-c;b=(f(1.)-f(-1.))/2; d=b*b-4*a*c
    if d<0: return None
    Qy=(-b+(-1)**branch*d**.5)/(2*a); Qi=(Qy+2*Qz)/3; us=[u(Qy)+s for s in sp]; U=[x for x,k in zip(us,mult) for _ in range(k)]
    return dict(Qy=Qy,Qz=Qz,Qi=Qi,us=us,U=U,A=(Qy,[Qz]*nz+[Qi]*nz+U),B=(Qz,[Qi]*nz+([Qz]*(nz-1))+[Qy]+U))
def mellin(c,nu,sigma):            # int_0^inf dz z^(sigma-1) sum_j c_j z^(2j) (1+z^2)^(-nu), analytically continued
    j=np.arange(len(c)); return (np.asarray(c)*.5*gamma(sigma/2+j)*gamma(nu-sigma/2-j)/gamma(nu)).sum()
def riem(p):                       # curvature R_abcd at r=1, directions: 0=r, 1.. = x_i  (R_ijij=p_i p_j ... sign as in schw: R_abab<0 for a sphere convention of gravity_a1)
    n=len(p); R=np.zeros((n+1,)*4)
    def put(a,b,v): R[a,b,a,b]=R[b,a,b,a]=v; R[a,b,b,a]=R[b,a,a,b]=-v
    for i in range(n):
        put(0,i+1,-p[i]*(p[i]-1))
        for j in range(i): put(j+1,i+1,-p[i]*p[j])
    return R
if __name__=='__main__':
    for mult,nz in (((6,),1),((4,),2)):
        for Qz in np.arange(-.6,.61,.1):
            for br in (0,1):
                s=solve(mult,Qz,br,nz)
                if s is None: continue
                try: a=exponents(*s['A']);b=exponents(*s['B'])
                except (AssertionError,ZeroDivisionError) as e: print('fail',Qz,br,e); continue
                print('mult',mult,'nz',nz,'Qz %.1f br %d'%(Qz,br),'Qy %.3f Qi %.3f u %.3f S %.3f'%(s['Qy'],s['Qi'],s['us'][0],a[4]),'| A: p_M %.3f p_y %.3f rest'%a[:2],np.round(a[2],3),'| B: p_M %.3f p_y %.3f rest'%b[:2],np.round(b[2],3))
