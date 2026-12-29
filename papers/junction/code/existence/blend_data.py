# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""The explicit F of proof2.md (a choice, stored as exact doubles): the numerical F for t <= 4, F_psi = (n, eps(t) psi) for t >= 4.5, blended between;
n, psi: centres from outer_data.py truncated at |k| <= 24; eps(t) = EPS e^{(lam-1)t} at the nodes.  python blend_data.py -> mid_final.npz"""
import numpy as np
SCR=__import__('os').environ.get('JSCR',str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/'); LAM=0.5697006242; EPS=.40925; KF=24
def graph(eps,m1):
    """coefficients (7,2 m1+1,2 m1+1) of (n, eps psi) in the coordinates (Re t1,..,Im t3,h)"""
    o=np.load(SCR+'outer_data.npz'); M=int(o['M']); r=np.arange(-M,M+1); a,b=np.meshgrid(r,r,indexing='ij'); cut=(a*a-a*b+b*b<=KF*KF); q=M-m1; box=slice(q,q+2*m1+1); s3=np.sqrt(3); w=np.exp(2j*np.pi/3)
    conjf=lambda c:np.conj(c[::-1,::-1]); z=o['z']*cut; h=-o['h']*cut; v=eps*o['vb']*cut; ww=conjf(v[::-1,::-1])      # psi1 = v, psi2 = v(-th) = conj(w)
    T=[(z+v+ww)/s3,(z+w*v+ww/w)/s3,(z+v/w+w*ww)/s3]; out=[]
    for t in T: out+=[(t+conjf(t))/2,(t-conjf(t))/2j]
    return np.array([x[box] [:,box] for x in out+[(h+conjf(h))/2]])
if __name__=='__main__':
    d=dict(np.load(SCR+'mid_data20.npz')); T=d['T']; m0=(d['F'].shape[-1]-1)//2; m1=int(np.ceil(1.1548*KF)); q=m1-m0; pad=lambda x:np.pad(x,[(0,0)]*(x.ndim-2)+[(q,q),(q,q)])
    F=pad(d['F']); N=pad(d['N']); step=lambda x:np.clip(x,0,1)**3*(10-15*np.clip(x,0,1)+6*np.clip(x,0,1)**2)
    for k,t in enumerate(T):
        s=step((t-4)/.5)
        if s>0: G=graph(EPS*np.exp((LAM-1)*t),m1); e=abs(F[k]-G).sum((-1,-2)).max(); F[k]=(1-s)*F[k]+s*G; print('t %.3f s %.3f  sum of |coefficients| of F_num - F_psi: %.2e'%(t,s,e)) if k%6==0 else 0
    d.update(F=F,N=N,KS=KF); np.savez(SCR+'mid_final.npz',**d)
