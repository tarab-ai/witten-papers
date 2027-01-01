# Section 5.3: Rayleigh-Ritz for functions g(d_p,d_q) in the three-point law, n=3 (upper bounds of eigenvalues; tries to find a value below j^2).
import numpy as np, scipy.linalg as sl
from numpy.polynomial import legendre as Lg
gx,gw=Lg.leggauss(48); J2=4.493409457909064**2
def nodes(r):
    S=[];T=[];W=[];C=[];
    cuts=sorted({q for q in (0.,r,1-r,1.,1-r/2,r/2,1-r*.9,1-r*.75,1-r*.25,1-r*.1) if 0<=q<=1})
    for a,b in zip(cuts,cuts[1:]):
        if b-a<1e-12: continue
        for u,wu in zip((a+b)/2+(b-a)/2*gx,(b-a)/2*gw):
            l,h=abs(u-r),min(1,u+r); mid=min(max(2-r-u,l),h)
            for p,q,ty in ((l,mid,0),(mid,h,1)):
                if q-p<1e-14: continue
                v=(p+q)/2+(q-p)/2*gx; w=(q-p)/2*gw*wu; S.append(np.full(48,u)); T.append(v)
                if ty==0: W.append(w*4.5*u*v*r); C.append((u*u+v*v-r*r)/(2*u*v))
                else: W.append(w*9*u*v*r*np.exp(u+v+r-2)); C.append(-(1-u)*(1-v)/(u*v))
    return map(np.concatenate,(S,T,W,C))
for r in (.03,.1,.2,.3,.5,.7,.9,1.):
    S,T,W,C=nodes(r); W=W/(3*r*r); out=[]
    for d in (8,14,18):
        X=(S+T-1)/1.0; Y=(S-T)/r; fs=[];gs=[];gt=[]     # total degree basis, plus layer variable z=max(s+t+r-2,0)
        z=np.maximum(S+T+r-2,0)/r; dz=(z>0)/r
        PX=[Lg.legval(X,np.eye(d+1)[k]) for k in range(d+1)]; DX=[Lg.legval(X,Lg.legder(np.eye(d+1)[k])) if k else 0*X for k in range(d+1)]
        PY=[Lg.legval(Y,np.eye(d+1)[k]) for k in range(d+1)]; DY=[Lg.legval(Y,Lg.legder(np.eye(d+1)[k])) if k else 0*X for k in range(d+1)]
        for i in range(d+1):
            for j in range(min(d+1-i,9)):
                fs.append(PX[i]*PY[j]); gs.append(DX[i]*PY[j]+PX[i]*DY[j]/r); gt.append(DX[i]*PY[j]-PX[i]*DY[j]/r)
        for i in range(1,7):
            for j in range(9): fs.append(z**i*PY[j]); q=i*z**(i-1)*dz*PY[j]; gs.append(q+z**i*DY[j]/r); gt.append(q-z**i*DY[j]/r)
        f,a,b=map(np.array,(fs,gs,gt)); M=(f*W)@f.T; E=(a*W)@a.T+(b*W)@b.T+(a*W*C)@b.T+(b*W*C)@a.T
        w,U=np.linalg.eigh(M); k=w>1e-11*w[-1]; Q=U[:,k]/np.sqrt(w[k]); ev=np.linalg.eigvalsh(Q.T@E@Q)/J2; out.append(ev[:4])
    print("r=%.2f"%r,"  ".join(np.array2string(o,precision=5,suppress_small=True) for o in out))
