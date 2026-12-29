# Mathematics, differential geometry and partial differential equations: calibrated (associative) three-folds in flat seven-space that describe domain walls between vacua of a
# supersymmetric gauge theory (Witten, hep-th/9706109, section 4). Nothing here concerns cryptography, security or code-breaking.
"""Pointwise maximum principles on U(1)-invariant associative planes P (containing K).  f = ln|v| - h/a has Lap_S f = |grad_P arg v|^2 - |grad_P ln|v||^2.
Claim to test (criterion fixed before the run): whenever grad_P f = 0, Lap_S f >= 0.  Fails if one random plane gives a value < -1e-9 (relative)."""
import numpy as np
rng=np.random.default_rng(1)
# coordinates: x,h,sg, v1,v2,w1,w2
def phi_tensor():
    T=np.zeros((7,)*3)
    def add(i,j,k,c):
        for (p,q,r),s in (((i,j,k),1),((j,k,i),1),((k,i,j),1),((j,i,k),-1),((i,k,j),-1),((k,j,i),-1)): T[p,q,r]+=s*c
    add(0,3,4,1);add(0,5,6,1);add(0,1,2,1)
    # Re (dv1+i dv2)(dw1+i dw2)(dh+i dsg)
    for a,ca in ((3,1),(4,1j)):
        for b,cb in ((5,1),(6,1j)):
            for c,cc in ((1,1),(2,1j)):
                z=(ca*cb*cc)
                if abs(z.real)>0: add(a,b,c,z.real)
    return T
F=phi_tensor()
def cross(a,b): return np.einsum('ijk,i,j->k',F,a,b)
def plane(a,v,w,constraint=None):
    K=np.array([0,0,a,-v.imag,v.real,w.imag,-w.real]); k=K/np.linalg.norm(K)
    y=rng.normal(size=7)*np.exp(rng.normal(size=7)); y-=k*(k@y)
    if constraint is not None:
        N=constraint; N=N-k*(k@N); J=cross(k,N); B=np.linalg.qr(np.array([N,J]).T)[0]; y-=B@(B.T@y)
    y/=np.linalg.norm(y); return K,np.array([k,y,cross(k,y)])
def logs(v,w):
    glv=np.array([0,0,0,v.real,v.imag,0,0])/abs(v)**2; gav=np.array([0,0,0,-v.imag,v.real,0,0])/abs(v)**2
    glw=np.array([0,0,0,0,0,w.real,w.imag])/abs(w)**2; gaw=np.array([0,0,0,0,0,-w.imag,w.real])/abs(w)**2; return glv,gav,glw,gaw
eh=np.eye(7)[1]
if __name__=='__main__':
    worst=dict(v=9,ctrl=9,)
    neg=0
    for t in range(200000):
        a=np.exp(rng.normal()*1.5); v=np.exp(rng.normal()*2+2j*np.pi*rng.random()); w=np.exp(rng.normal()*2+2j*np.pi*rng.random())
        glv,gav,glw,gaw=logs(v,w); N=glv-eh/a; K,P=plane(a,v,w,N)
        A=np.sum((P@gav)**2); B=np.sum((P@glv)**2); r=(A-B)/(A+B)
        if r<worst['v']: worst['v']=r; info=(a,v,w,A,B)
        neg+=r<-1e-9
        K,P=plane(a,v,w); A=np.sum((P@gav)**2); B=np.sum((P@glv)**2); worst['ctrl']=min(worst['ctrl'],(A-B)/(A+B))
    print('min relative Lap f at grad f = 0:',worst['v'],'negative cases',neg,'of 200000; example',info); print('control (no condition on grad f), must be negative:',worst['ctrl'])
