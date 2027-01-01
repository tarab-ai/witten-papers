# Context (true and complete): mathematics, moduli spaces of SU(2) monopoles on R^3 (Sen's conjecture): Gibbons-Manton metric, clusters at incomparable distances. Nothing here concerns cryptography or security.
import numpy as np
from scipy.linalg import eigh
def dirac(r,n):
    """potential w with curl w = grad(1/(2|r|)), string along -n"""
    R=np.linalg.norm(r); return -np.cross(n,r)/(2*R*(R+n@r))
def gm(x,groups,strings):
    """metric matrix in (x_i,psi_i); only pairs inside one group interact"""
    k=len(x); P=np.eye(k); A=np.zeros((k,k,3))
    for g in groups:
        for i in g:
            for j in g:
                if i==j: continue
                r=x[i]-x[j]; h=1/(2*np.linalg.norm(r)); P[i,i]-=h; P[i,j]+=h
                w=dirac(x[i]-x[j],strings[(i,j)]); A[i,i]+=w; A[i,j]-=w
    Pi=np.linalg.inv(P); G=np.zeros((4*k,4*k))
    for i in range(k):
        for j in range(k): G[3*i:3*i+3,3*j:3*j+3]+=P[i,j]*np.eye(3)
    B=np.zeros((k,4*k))
    for i in range(k):
        for j in range(k): B[i,3*j:3*j+3]=A[i,j]
        B[i,3*k+i]=1
    return G+B.T@Pi@B
# curl check
n=np.array([0,0,1.]); r=np.array([.7,-.4,1.1]); e=1e-5
J=np.array([(dirac(r+e*v,n)-dirac(r-e*v,n))/(2*e) for v in np.eye(3)])
c=np.array([J[1,2]-J[2,1],J[2,0]-J[0,2],J[0,1]-J[1,0]]); print('curl w - grad 1/2r :',c+r/(2*np.linalg.norm(r)**3))
rng=np.random.default_rng(1)
def unit():
    v=rng.normal(size=3); return v/np.linalg.norm(v)
print('k=5: groups {0,1,2},{3,4}; inner distances d1 (pair 0,1), d2 (to 2), d3 (pair 3,4); separation s')
print('worst of 200 random orientations: s * max |generalized eigenvalue - 1|')
for d1,d2,d3,s in [(4,4,4,100),(4,4,4,1000),(4,40,4,1000),(4,200,60,1000),(4,2000,200,10000),(4,30,300,3000),(6,3000,3000,30000),(4,250,250,1000)]:
    worst=0
    for _ in range(200):
        a=np.zeros(3); x=[a,a+d1*unit()]; x.append(a+d2*unit()+0*a); b=s*unit(); x+= [b,b+d3*unit()]; x=np.array(x)
        if np.linalg.norm(x[1]-x[2])<4: continue
        st={}
        for i in range(5):
            for j in range(5):
                if i<j: st[i,j]=(x[i]-x[j])/np.linalg.norm(x[i]-x[j]); st[j,i]=-st[i,j]
        # string of the inter-cluster pairs: along the direction b (fixed, locally constant gauge)
        for i in (0,1,2):
            for j in (3,4): st[i,j]=-b/s; st[j,i]=b/s
        full=gm(x,[range(5)],st); prod=gm(x,[(0,1,2),(3,4)],st)
        w=eigh(full,prod,eigvals_only=True); worst=max(worst,np.abs(w-1).max())
    print('d1=%g d2=%g d3=%g s=%g : %.4f'%(d1,d2,d3,s,worst*s))
