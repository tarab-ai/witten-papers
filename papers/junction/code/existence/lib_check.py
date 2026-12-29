# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS check of the library calls (inv, svd, qr, 2-norm) in const_mid.py and layer_frame.py: both programs are run again, and every result of such a call is verified
by elementary arithmetic (sums, products, one Cholesky elimination written out below), so nothing is assumed about the library.
  2-norm s of A        :  (s(1+1e-9))^2 - A^T A  is positive definite  (Gram matrix of the smaller side), so |A| <= s(1+1e-9)
  smallest sing. value :  A^T A - (s(1-1e-9))^2  is positive definite
  inverse X of M       :  rho = |1 - M X| (Frobenius norm, rounding added) -> |M^{-1} - X| <= |X| rho/(1-rho)
  qr                   :  |Q^T Q - 1| and |N - Q Q^T N|/|N|
Positive definite: the elimination of B - 1e-12 tr(A^T A) has only positive pivots; for n <= 8 (and at most 14 rows) the rounding errors of the Gram matrix and of the elimination are together
below 1e-13 tr(A^T A).  The allowances in the two programs are UPR = 1 + 1e-9 on every supremum; the single operations need a few 1e-16 of it.
usage: python lib_check.py first last   (cells of const_mid.py; compares with the table const_mid_0_400.npz)   |   python lib_check.py layer"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, runpy
import const_mid as cm
la=np.linalg; inv0,svd0,qr0,norm0=la.inv,la.svd,la.qr,la.norm; W=dict(inv=0.,qr_orth=0.,qr_range=0.,norm_calls=0,inv_calls=0,smin_calls=0,qr_calls=0,pivot=9.)
def posdef(B):
    """all pivots of the symmetric elimination positive; B (..,n,n)"""
    B=np.array(B); n=B.shape[-1]
    for k in range(n):
        p=B[...,k,k]; assert (p>0).all(),('pivot',k,p.min()); W['pivot']=min(W['pivot'],float(p.min()))
        c=B[...,k+1:,k]/p[...,None]; B[...,k+1:,k+1:]=B[...,k+1:,k+1:]-c[...,:,None]*B[...,k,None,k+1:]
def gram(A): return np.einsum('...ji,...jk->...ik',A,A)
def check_max(A,s):                                           # A (..,m,n)
    A=A if A.shape[-1]<=A.shape[-2] else np.swapaxes(A,-1,-2); H=gram(A); tr=np.trace(H,axis1=-2,axis2=-1); k=tr>0; n=H.shape[-1]
    posdef((((s*(1+1e-9))**2-1e-12*tr)[...,None,None]*np.eye(n)-H)[k]/tr[k][...,None,None]); W['norm_calls']+=int(k.sum())
def opn(A):
    B=np.moveaxis(A,-1,0); s=norm0(B,2,axis=(-2,-1)); check_max(B,s); return s
def svd(A,compute_uv=True):
    assert compute_uv is False and A.shape[-1]<=A.shape[-2]; s=svd0(A,compute_uv=False); H=gram(A); tr=np.trace(H,axis1=-2,axis2=-1); n=H.shape[-1]
    posdef((H-((s[...,-1]*(1-1e-9))**2+1e-12*tr)[...,None,None]*np.eye(n))/tr[...,None,None]); W['smin_calls']+=s[...,0].size; return s
def inv(M):
    X=inv0(M); f=lambda A:np.sqrt((A*A).sum((-1,-2))); R=np.eye(M.shape[-1])-np.einsum('...ij,...jk->...ik',M,X); rho=f(R)+1e-15*f(M)*f(X); W['inv']=max(W['inv'],float((rho/(1-rho)).max())); assert W['inv']<1e-11; W['inv_calls']+=rho.size; return X
def qr(A):
    Q,R=qr0(A); f=lambda A:np.sqrt((A*A).sum((-1,-2))); W['qr_orth']=max(W['qr_orth'],float(f(gram(Q)-np.eye(Q.shape[-1])).max())); P=np.einsum('...ij,...kj,...kl->...il',Q,Q,A); W['qr_range']=max(W['qr_range'],float((f(A-P)/f(A)).max())); assert W['qr_orth']<1e-12 and W['qr_range']<1e-12; W['qr_calls']+=len(Q); return Q,R
la.inv,la.svd,la.qr=inv,svd,qr; cm.opn_=opn
rep=lambda:print('verified: 2-norms %d (n = 4 or 8), inverses %d with |M^{-1} - X|/|X| <= %.1e, smallest singular values %d, frames %d with |Q^T Q - 1| <= %.1e, |N - Q Q^T N|/|N| <= %.1e ; smallest pivot / trace %.1e'%(W['norm_calls'],W['inv_calls'],W['inv'],W['smin_calls'],W['qr_calls'],W['qr_orth'],W['qr_range'],W['pivot']),flush=True)
if __name__=='__main__':
    if sys.argv[1]=='layer':
        sys.argv=['layer_frame.py','const_mid_0_400.npz']; runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)),'layer_frame.py'),run_name='__main__'); rep(); sys.exit()
    i0,i1=int(sys.argv[1]),int(sys.argv[2]); C=cm.Cells(); tab=np.load(cm.SCR+'const_mid_0_400.npz'); LV=(((300,99.),),((240,99.),(720,.9)),((240,99.),(720,.9),(1800,.35))); F_=[cm.Fld(cm.points(x)) for x in LV]; dmax=0.
    for i in range(i0,min(i1,len(C.L)-1)+1):
        o=C.get(i); e=cm.consts(o,F_[0 if o['t1']<-.5 else (1 if o['t1']<2.5 else 2)]); d=max(abs(float(e[k])-float(tab[k][i]))/max(abs(float(tab[k][i])),1e-300) for k in e if k in tab.files); dmax=max(dmax,d)
        if i%10==0: print('cell %d, largest relative difference from the table so far %.1e'%(i,dmax),flush=True)
    print('cells %d..%d of %d'%(i0,min(i1,len(C.L)-1),len(C.L)),'largest relative difference from the table %.1e'%dmax); rep()
