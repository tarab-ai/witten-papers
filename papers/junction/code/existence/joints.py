# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS: y^ made exactly C^1 in t (proof3.md, Section 3; correction E1 of referee/report5.md).
The stored polynomials P_k (elements), Q_k (elements of q) agree at the joints only up to rounding, and at TS the last element was fitted to the stored doubles of n, psi, lam.
Definition (exact real numbers):   y^ = Av[ P_k + H_k ]  for t0 <= t <= TS ,   y^ = Av[ series(n, psi, lam exact) + Q_k + G_k + E ]  for t >= TS ,   Av = average over the group G,
H_k, G_k = the cubic Hermite polynomials in t which bring value and slope at every joint to the mean of the two sides (at t0: slope P_0(t0) - C, value P_0(t0) unchanged; at the end of q: 0, 0);
E = the cubic Hermite polynomial on [TS, TS + LE] with the value and slope of  P_90 - series - Q_0  at TS and with value and slope 0 at TS + LE.   Nothing is changed at TS on the left.
All defects are linear in the data, so Av commutes with the construction and does not increase any of the norms below.
Evaluation: every defect is a sum of products of doubles; products are split exactly (Dekker), sums are compensated (Ogita-Rump-Oishi, Sum2, quoted: |res - s| <= u|s| + gam_{n-1}^2 sum|x_i|).
Output joints.npz: norms of the defects,  L^2(T^2) with the factor |k|^p (1 + TC^2|k|^2), p = 0,1,2, and l^1 with the factor |k|^p, p = 0..3; sizes of the averaging defect.
usage: python joints.py"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction as Fr
from mpmath import mp,mpf
SCR=os.environ.get('JSCR',str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/'); U=2.**-53; UP=1+1e-9; LAM=0.56970062421587819; EPS=.40925; l=1-LAM; TC=.0023; TQ=35/6; LE=float(os.environ.get('LE','%.17g'%(2/3)))
def two_sum(a,b): s=a+b; z=s-a; return s,(a-(s-z))+(b-z)
def two_prod(a,b):
    p=a*b; c=134217729.; x=c*a; ah=x-(x-a); al=a-ah; y=c*b; bh=y-(y-b); bl=b-bh; return p,((ah*bh-p)+ah*bl+al*bh)+al*bl
def dd(x):                                                   # exact rational or mpf (40 digits) -> two doubles, relative error <= 2^-105
    if isinstance(x,Fr): h=float(x); return h,float(x-Fr(h))
    h=float(x); return h,float(x-mpf(h))
def dot(terms):
    """terms: list of ((w_hi,w_lo), array); -> |sum w a| bounded above entrywise (value + error of the evaluation), and the value"""
    s=None; e=0.; ab=0.; n=0
    for (w,wl),a in terms:
        p,q=two_prod(w,a); r=wl*a; ab=ab+abs(p); n+=3
        if s is None: s=np.zeros_like(p); e=np.zeros_like(p)
        for x in (p,q,r): s,d=two_sum(s,x); e=e+d
    v=s+e; gm=(n+2)*U; return v,U*abs(v)*1.01+(2*gm**2+4*U*U)*ab*1.01+1e-290           # 1e-290: products below the normal range
def wave(M): r=np.arange(-M,M+1.); return np.sqrt(r[:,None]**2-r[:,None]*r[None]+r[None]**2)
RI=lambda c:np.stack([c.real,c.imag])                         # (2,...,7,n,n)
def norms(v,er=0.):
    """v (2,7,n,n) real and imaginary parts, er = entrywise error"""
    K=wave((v.shape[-1]-1)//2); a=np.sqrt(((abs(v)+er)**2).sum((0,1))); return np.array([np.sqrt(((a*K**p*(1+TC*TC*K*K))**2).sum()) for p in (0,1,2)]+[(a*K**p).sum() for p in (0,1,2,3)])*UP
def rotdef(c):
    """c o rotation - c for the generator (a,b) -> (b,-a-b), cyclic shift of (t_1,t_2,t_3); the other generators hold exactly for the stored doubles (checked), so |Av c - c| <= |rotdef c| in every norm depending on |k|"""
    M=(c.shape[-1]-1)//2; r=np.arange(-M,M+1); m,n=np.meshgrid(r,r,indexing='ij'); t=c[...,0:6:2,:,:]+1j*c[...,1:6:2,:,:]; h=c[...,6,:,:]; ok=abs(n-m)<=M; at=lambda x:np.where(ok,x[...,np.where(ok,n-m,0)+M,-m+M],0)
    fl=lambda x:x[...,::-1,::-1]; sw=lambda x:np.swapaxes(x,-1,-2); assert not (np.count_nonzero(c-np.conj(fl(c)))+np.count_nonzero(t.imag)+np.count_nonzero(h+fl(h))+np.count_nonzero(t*((m+n-1)%3!=0))+np.count_nonzero(h*((m+n)%3!=0))+np.count_nonzero(sw(t)[...,[1,0,2],:,:]-t)+np.count_nonzero(sw(h)+h))
    dt=at(t)[...,[2,0,1],:,:]-t; dh=at(h)-h; q=np.conj(fl(dt)); o=np.zeros_like(c); o[...,0:6:2,:,:]=(dt+q)/2; o[...,1:6:2,:,:]=(dt-q)/2j; o[...,6,:,:]=dh; return o
def hermite(dv,ds,h):
    """dv, ds = sums over the two ends of the norms of the corrections of value and slope; -> bounds of the norms of H, H_t, H_tt on the element of length h (|h00|, |h01| <= 1, |h10|, |h11| <= 4h/27, ...)"""
    return np.array([dv+4/27*h*ds,1.5/h*dv+ds,6/h/h*dv+4/h*ds])*UP
def main():
    mp.dps=40; z=np.load(SCR+'fhat.npz'); c,ed,cone,f,qc,eq=[z[k] for k in ('c','ed','cone','f','qc','eq')]; o=np.load(SCR+'outer_hp.npz'); ne=len(ed)-1; P1=c.shape[1]; TS=float(ed[-1]); assert TS==4.5 and eq[0]==TS and abs(eq[-1]-TQ)<1e-15; one=(1.,0.)
    rat=lambda a,b:Fr(float(b))-Fr(float(a)); sl=lambda h,p,s:dd(Fr(2*p)*(s**(p-1))/h); val=lambda C,s:[((float(s**p),0.),RI(C[p])) for p in range(len(C))]; slo=lambda C,s,h:[(sl(h,p,s),RI(C[p])) for p in range(1,len(C))]; neg=lambda T:[((-w[0],-w[1]),a) for w,a in T]
    # exact cone: six modes 1/(2 sqrt3) (times 1, i)
    x=1/(2*mp.sqrt(3)); X,Xl=dd(x); cr=RI(cone); nz=cr!=0; assert abs(abs(cr[nz])-X).max()<=2*U*X; clo=np.where(nz,np.sign(cr)*((X-abs(cr))+Xl),0.)
    Jv,Js=[],[]; C0,h0=np.array(c[0]),rat(ed[0],ed[1])         # Jv[i], Js[i] = norms of the whole defect at the joint i = 0..ne-1
    Jv.append(np.zeros(7)); Js.append(norms(*dot(val(C0,-1)+[((-1.,0.),cr),((-1.,0.),clo)]+neg(slo(C0,-1,h0))))); av=[]; prev,hp=C0,h0; SY=[]
    for k in range(ne):
        C=np.array(c[k]); h=rat(ed[k],ed[k+1]); hf=float(h)
        if k: Jv.append(norms(*dot(val(C,-1)+neg(val(prev,1))))); Js.append(norms(*dot(slo(C,-1,h)+neg(slo(prev,1,hp)))))
        prev,hp=C,h
        # averaging defect of y, y_t, y_tt: sup over |u| <= 1 by the sum over the powers; and its size against the allowance of resid_mid.py
        D=rotdef(C); p=np.arange(P1); w=[np.ones(P1),p*2/hf,p*(p-1)*4/hf**2]; s=lambda A,w_:RI((abs(A)*w_[:,None,None,None]).sum(0)); nD=[norms(s(D,w_)) for w_ in w]; nC=[norms(s(C,w_)) for w_ in w]; av.append(nD)
        R=[nD[0][1]/nC[0][1],nD[1][1]/nC[1][1],(nD[0][0]+nD[1][0])/(nC[0][0]+nC[1][0]),(nD[1][0]+nD[2][0])/(nC[1][0]+nC[2][0])]; assert max(R)<8*U,('averaging',k,max(R)/U); SY.append([nC[0][3]+nC[1][3],nC[0][4],nC[1][3]+nC[2][3],nC[1][4],max(R)/U])
    # TS: P_ne-1(1) - series(TS) - Q_0(-1)  (series with the stored f_0, f_1, LAM), then the difference to the exact n, psi, lam
    e=[mp.exp(j*(mp.log(mpf(EPS))+(mpf(LAM)-1)*mpf(TS))) for j in range(len(f))]; m0=(c.shape[-1]-1)//2; mf=(f.shape[-1]-1)//2; mq=(qc.shape[-1]-1)//2; m1=max(m0,mf,mq); pd=lambda a:np.pad(a,((0,0),)+((m1-a.shape[-1]//2,)*2,)*2); hq=[rat(eq[k],eq[k+1]) for k in range(len(eq)-1)];
    L_=[pd(x_) for x_ in prev]; Q_=[pd(x_) for x_ in qc[0]]; Fv=[(dd(-e[j]),RI(pd(f[j]))) for j in range(len(f))]; Fs=[(dd(-j*(mpf(LAM)-1)*e[j]),RI(pd(f[j]))) for j in range(1,len(f))]
    Dv,ev=dot(val(L_,1)+Fv+neg(val(Q_,-1))); Ds,es=dot(slo(L_,1,hp)+Fs+neg(slo(Q_,-1,hq[0]))); nv,ns=norms(Dv,ev),norms(Ds,es); print('TS: with the stored n, psi, lam: value L2 %.2e l1 %.2e ; slope L2 %.2e l1 %.2e'%(nv[0],nv[3],ns[0],ns[3]))
    rz,rh,rv=[float(o[k]) for k in ('rz','rh','rvb')]; dl=float(o['rlam'])+abs(float(o['lam'])-LAM)+1e-17; E1=float(e[1]); sp=np.array([1.]+[(10*p/np.e)**p for p in range(1,6)]); S2=np.array([sp[p]+TC**2*(20/np.e)**2*(1 if p==0 else 0)+(TC**2*(10*(p+2)/np.e)**(p+2) if p else 0) for p in (0,1,2)])      # sup_k |k|^p e^{-|k|/10} = (10 p/e)^p
    S=np.r_[S2,sp[:4]]; Rn=np.r_[np.full(3,np.hypot(rz,rh)),np.full(4,np.sqrt(2)*rz+rh)]*S*UP; Rp=np.r_[np.full(3,np.sqrt(2)*rv),np.full(4,2*np.sqrt(2)*rv)]*S*UP                                  # n: t_j = z/sqrt3, h ; psi: t_j = (w^j v + w^-j v')/sqrt3
    nf=[norms(RI(x_)) for x_ in f]; lam_v=sum(j*TS*dl*1.01*float(e[j])*nf[j] for j in range(1,len(f))); lam_s=sum((j*dl+j*l*j*TS*dl)*1.01*float(e[j])*nf[j] for j in range(1,len(f)))
    TSv,TSs=(nv+Rn+E1*Rp+lam_v)*UP,(ns+l*E1*Rp+lam_s)*UP; print('TS: with the exact n, psi, lam: value L2 <= %.2e (gradient %.2e) ; slope L2 <= %.2e'%(TSv[0],TSv[1],TSs[0]))
    # q: joints and end
    qv,qs=[np.zeros(7)],[np.zeros(7)]; nq=len(qc)
    for k in range(1,nq): qv.append(norms(*dot(val(qc[k],-1)+neg(val(qc[k-1],1))))); qs.append(norms(*dot(slo(qc[k],-1,hq[k])+neg(slo(qc[k-1],1,hq[k-1])))))
    qv.append(norms(*dot(val(qc[-1],1)))); qs.append(norms(*dot(slo(qc[-1],1,hq[-1])))); half=np.r_[np.full(nq,.5),1.]      # at the end the whole value is removed
    G=np.array([hermite(half[k]*qv[k]+half[k+1]*qv[k+1],half[k]*qs[k]+half[k+1]*qs[k+1],float(hq[k])) for k in range(nq)])
    p=np.arange(qc.shape[1]); nQ=np.array([[norms(RI((abs(qc[k])*w_[:,None,None,None]).sum(0)))+norms(RI((abs(rotdef(qc[k]))*w_[:,None,None,None]).sum(0))) for w_ in (np.ones(len(p)),p*2/float(hq[k]),p*(p-1)*4/float(hq[k])**2)] for k in range(nq)])
    rf=np.array([norms(RI(rotdef(x_))) for x_ in f]); Rf=max(r_[3]/n_[3] for r_,n_ in zip(rf,nf))/U; assert Rf<4 and max(r_[4]/n_[4] for r_,n_ in zip(rf,nf))/U<4
    Jv,Js=np.array(Jv+[np.zeros(7)]),np.array(Js+[np.zeros(7)]); w0=np.r_[1.,np.full(ne-1,.5),0.]; H=np.array([hermite(w0[k]*Jv[k]+.5*Jv[k+1]*(k<ne-1),w0[k]*Js[k]+.5*Js[k+1]*(k<ne-1),ed[k+1]-ed[k]) for k in range(ne)])
    print('joints between elements: value jump L2 %.1e .. %.1e , slope jump L2 max %.1e ; t0: slope %.1e ; joints of q: value %.1e slope %.1e'%(Jv[1:ne,0].min(),Jv[1:ne,0].max(),Js[1:ne,0].max(),Js[0,0],max(x_[0] for x_ in qv),max(x_[0] for x_ in qs)))
    print('averaging: |Av y - y| / (u |y|) (sums of moduli over the powers of u; y_1, y_1t, Y, Y_t): max %.2f over all elements, allowed 8 in resid_mid.py ; series: max %.2f, allowed 4 in eta.py'%(max(x_[4] for x_ in SY),Rf))
    # y^ minus the stored functions, l^1 bounds with |k|^p, p <= 3, and with d_t^j, j <= 2 (needed: p <= 3 for j <= 1, p <= 2 for j = 2); the constants of const_mid.py get twice this as an additional radius
    pick=lambda A:max(A[0][3:].max(),A[1][3:].max(),A[2][3:6].max()); av=np.array(av); el=[2*pick(H[k]+av[k]) for k in range(ne)]; rs_=[sum((j*l)**i*float(e[j])*rf[j]*1.01 for j in range(len(f)))+(Rn if i==0 else 0)+l**i*E1*Rp*1.01+sum((j*l)**i*float(e[j])*nf[j]*j*300*dl for j in range(len(f))) for i in (0,1,2)]
    np.savez(SCR+'joints.npz',ed=ed,eq=eq,H=H,G=G,TSv=TSv,TSs=TSs,SY=np.array(SY),SYs=np.array([sum((1+j*l)*float(e[j])*nf[j][3] for j in range(len(f))),sum(float(e[j])*nf[j][4] for j in range(len(f))),sum((j*l+(j*l)**2)*float(e[j])*nf[j][3] for j in range(len(f))),sum(j*l*float(e[j])*nf[j][4] for j in range(len(f)))])*UP,err_el=np.array(el)*UP,err_ser=2*pick(rs_)*UP,err_E=2*pick(hermite(TSv,TSs,LE))*UP,LE=LE,err_q=np.array([2*pick(nQ[k]+G[k]) for k in range(nq)])*UP)
    print('additional radius of all constants: elements max %.1e (median %.1e), series %.1e, E (length %.4f) %.1e, q %s'%(max(el),np.median(el),2*pick(rs_),LE,2*pick(hermite(TSv,TSs,LE)),' '.join('%.1e'%(2*pick(nQ[k]+G[k])) for k in range(nq))))
    k=int(np.argmax(H[:,0,0])); print('largest correction H: |H| <= %.1e, |H_t| <= %.1e, |H_tt| <= %.1e (L2)'%tuple(H[:,i,0].max() for i in (0,1,2)))
if __name__=='__main__': main()
