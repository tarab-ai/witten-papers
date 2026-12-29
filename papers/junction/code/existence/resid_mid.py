# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS upper bounds of  sup_t ||R||, sup_t ||R_t||  (L^2(T^2), mean) of R = psi(y + y_t, y_1, y_2, .) for y = F^ on each element t0 <= t <= TS (proof3.md, Section 6).
R is a polynomial of degree <= 3 PT in u: its sup over [-1,1] is <= (max over MU Chebyshev points)/cos(pi 3 PT/(2 MU)) (Ehlich-Zeller, quoted; applied to the
linear functionals of a Hilbert space).  The mean over T^2 of |R|^2 is the mean over the L x L grid, L > 2 * 3 * M (exact for trigonometric polynomials).
Values on the grid: v = E c E^T by matrix products of numbers split into parts of 22 bits, so that the leading products and sums are exact in double precision;
the table E is taken from mpmath (leading part + remainder).  The remaining rounding errors are bounded term by term.
usage: python resid_mid.py first last [step]   ->  resid_mid_first_last.npz"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
import sys,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../local-model'))
import numpy as np
from mpmath import mp
from base import PSI
SCR=__import__('os').environ.get('JSCR',str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/'); U=2.**-53; UP=1+1e-9; NZ=[(i,j,k,l,float(round(PSI[i,j,k,l]))) for i,j,k,l in np.argwhere(abs(PSI)>1e-12)]; BITS=22
def split(x,scale=None):                                     # x = hi + lo exactly, hi a multiple of q = scale 2^-BITS, |hi| <= about scale
    s=2.**np.ceil(np.log2(max(abs(x).max() if scale is None else scale,1e-290))); q=s*2.**-BITS; hi=np.round(x/q)*q; return hi,x-hi
class Tab:
    def __init__(s,L,M):
        mp.prec=130; s.L,s.M=L,M; c=[mp.cos(2*mp.pi*j/L) for j in range(L)]; q=2.**-BITS; hi=np.array([float(mp.nint(x/q))*q for x in c]); lo=np.array([float(x-mp.mpf(h)) for x,h in zip(c,hi)]); si=[mp.sin(2*mp.pi*j/L) for j in range(L)]; hs=np.array([float(mp.nint(x/q))*q for x in si]); ls=np.array([float(x-mp.mpf(h)) for x,h in zip(si,hs)])
        ix=np.outer(np.arange(L),np.arange(-M,M+1))%L; s.Hc,s.Lc,s.Hs,s.Ls=hi[ix],lo[ix],hs[ix],ls[ix]; s.n=2*M+1; assert s.n*2*2<2**(53-2*BITS)
    def __call__(s,c):
        """values (L,L) of the real function with coefficients c (hermitian, n x n) and a bound of the error, pointwise"""
        a,b=c.real,c.imag; m=max(abs(a).max(),abs(b).max(),1e-290); (a1,a0),(b1,b0)=split(a,m),split(b,m)
        # stage 1: E c over the first index:  re = C a - S b, im = C b + S a ; hi*hi exact
        re1,im1=s.Hc@a1-s.Hs@b1,s.Hc@b1+s.Hs@a1; re0=s.Hc@a0+s.Lc@a-s.Hs@b0-s.Ls@b; im0=s.Hc@b0+s.Lc@b+s.Hs@a0+s.Ls@a; k1=(4*s.n+8)*U*2.**-BITS*4*s.n*m      # rounding of the small parts
        re,im=re1+re0,im1+im0; er=re1-(re-re0) if False else 0.; d=2*U*1.01      # |re - exact| <= u|re| + k1
        # stage 2: real part of (re + i im)(C - ... )^T : v = re C^T - im S^T
        mr=max(abs(re).max(),abs(im).max(),1e-290); (r1,r0),(i1,i0)=split(re,mr),split(im,mr); v1=r1@s.Hc.T-i1@s.Hs.T; v0=r0@s.Hc.T+re@s.Lc.T-i0@s.Hs.T-im@s.Ls.T; k2=(4*s.n+8)*U*2.**-BITS*4*s.n*mr
        row=(abs(re).sum(1)+abs(im).sum(1))*(U*1.01)+2*s.n*k1; v=v1+v0; return v,row[:,None]+U*1.01*abs(v)+k2
def fields(c,k1,k2,T):                                       # list of coefficient arrays (7,n,n) -> values (7,L,L), pointwise error of the Euclidean norm, max
    v,e=zip(*[T(x) for x in c]); return np.array(v),np.sqrt((np.array(e)**2).sum(0))*UP
def psi3(a,b,d):
    o=np.zeros_like(a); s=np.zeros_like(a[0])
    for i,j,k,l,g in NZ: x=a[i]*b[j]*d[k]; o[l]+=g*x
    return o
def triple(A,B,C):
    """psi(a,b,c,.) and pointwise error bound: (24+6) u sum |a_i||b_j||c_k| <= 30 u |a|_1 |b|_1 |c|_1 per component is replaced by the Cauchy bound over the 24 terms"""
    (a,ea),(b,eb),(c,ec)=A,B,C; no=lambda v:np.sqrt((v*v).sum(0)); na,nb,nc=no(a),no(b),no(c); return psi3(a,b,c),(ea*nb*nc+na*eb*nc+na*nb*ec)*1.001+30*U*np.sqrt(7*24.)*na*nb*nc
if __name__=='__main__':
    q=np.load(SCR+'fhat.npz'); c,ed=q['c'],q['ed']; ne,P1=c.shape[:2]; PT=P1-1; MU=64; fac=1/np.cos(np.pi*3*PT/(2*MU)); us=np.cos(np.pi*(np.arange(MU)+.5)/MU); P=np.arange(P1); out=[]; tabs={}
    i0,i1=int(sys.argv[1]),min(int(sys.argv[2]),ne-1); st=int(sys.argv[3]) if len(sys.argv)>3 else 1
    for k in range(i0,i1+1,st):
        t_=time.time(); h=ed[k+1]-ed[k]; C=c[k]; m=(C.shape[-1]-1)//2; r=np.arange(-m,m+1); ring=np.maximum(abs(r[:,None]),abs(r[None])); K=np.sqrt(r[:,None]**2-r[:,None]*r[None]+r[None]**2.); w=np.arange(P1)*2/h
        # small box: the part outside goes into the error (L^2 norms)
        tail=lambda M:(abs(C).sum(0)*(1+K)*(ring>M)).sum(); M=next((M for M in range(8,m+1) if tail(M)*(PT*PT*4/h/h+1)<1e-15),m); M=max(M,8); L=6*M+1; L=next(x for x in range(L,2*L) if max(p for p in range(2,x+1) if x%p==0 and all(p%z for z in range(2,int(p**.5)+1)))<=7)
        if (L,M) not in tabs: tabs[(L,M)]=Tab(L,M)
        T=tabs[(L,M)]; B=slice(m-M,m+M+1); Cb=C[...,B,B]; rr=r[B]; k1=1j*(rr[:,None]-rr[None]/2); k2=1j*np.ones((2*M+1,1))*rr[None]*np.sqrt(.75); Kb=K[B][:,B]; best=np.zeros(2)
        # rounding of the evaluation in u and of the factors ik: relative (2 PT + 12) u of the sums of moduli, as a change of y, in L^2
        S0=np.sqrt(((abs(C).sum(0))**2).sum(0)); S1=np.sqrt(((abs(C)*w[:,None,None,None]).sum(0)**2).sum(0)); S2=np.sqrt(((abs(C)*(w*np.maximum(np.arange(P1)-1,0)*2/h)[:,None,None,None]).sum(0)**2).sum(0)); g=(2*PT+20)*U; l2=lambda s:np.sqrt((s*s).sum())*UP; tl=tail(M)*UP*(PT*PT*4/h/h+1)
        dy=dict(a=g*l2(S0*K)+tl,at=g*l2(S1*K)+tl,Y=g*(l2(S0)+l2(S1))+tl,Yt=g*(l2(S1)+l2(S2))+tl)
        for u in us:
            y=np.tensordot(u**P,Cb,1); y1=np.tensordot(P*u**np.maximum(P-1,0),Cb,1)*2/h; y2=np.tensordot(P*(P-1)*u**np.maximum(P-2,0),Cb,1)*4/h/h
            Y,Yt,a,b,at,bt=[fields(x,None,None,T) for x in (y+y1,y1+y2,y*k1,y*k2,y1*k1,y1*k2)]; mx=lambda f:float(np.sqrt((f[0]**2).sum(0)).max()+f[1].max())
            R,eR=triple(Y,a,b); Z=[triple(Yt,a,b),triple(Y,at,b),triple(Y,a,bt)]; Rt=Z[0][0]+Z[1][0]+Z[2][0]; eRt=Z[0][1]+Z[1][1]+Z[2][1]+4*U*(abs(Z[0][0]).sum(0)+abs(Z[1][0]).sum(0)+abs(Z[2][0]).sum(0))
            mY,mYt,ma,mb,mat,mbt=[mx(f) for f in (Y,Yt,a,b,at,bt)]; rms=lambda v,e:np.sqrt((v*v).sum(0).mean())+np.sqrt((e*e).mean())
            chR=dy['Y']*ma*mb+mY*dy['a']*(ma+mb); chRt=dy['Yt']*ma*mb+mYt*dy['a']*(ma+mb)+dy['Y']*(mat*mb+ma*mbt)+mY*(dy['at']*(ma+mb)+dy['a']*(mat+mbt))
            best=np.maximum(best,[(rms(R,eR)+chR*1.001)*UP,(rms(Rt,eRt)+chRt*1.001)*UP]); last=(rms(eR*0+0*R,eR),chR,chRt)
        best*=fac; out.append((k,ed[k],ed[k+1],best[0],best[1],M)); print('element %d t %.3f..%.3f box %d grid %d  ||R|| <= %.2e  ||R_t|| <= %.2e   (rounding part %.0e %.0e %.0e)  %.0fs'%((k,ed[k],ed[k+1],M,L)+tuple(best)+last+(time.time()-t_,)),flush=True)
        np.savez(SCR+'resid_mid_%d_%d.npz'%(i0,i1),r=np.array(out))
