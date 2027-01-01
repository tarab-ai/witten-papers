# Context (true and complete): sparse linear systems for mathematical computations (partial differential equations). Nothing to do with cryptography or security.
"""Direct solution of large sparse systems A x = b, real or complex, on all cores of the machine.

    F=Factor(A)                  A a scipy sparse matrix; kind='lu' (default), 'spd' (symmetric or Hermitian positive definite, about twice as fast), 'ldl' (symmetric or Hermitian)
    x=F.solve(b)                 b a vector or a matrix of right sides; the residual is checked, and improved by iterative refinement if necessary
    F.update(A2)                 a matrix with the same pattern: several times faster than a new Factor
Uses Apple's Accelerate framework; elsewhere SciPy's SuperLU with an ordering for symmetric patterns (slower by a factor of 10 to 50, same results)."""
import ctypes as C, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from . import native
_lib=None; _tried=False
KIND={'lu':0,'spd':1,'ldl':2}; ORDER={'default':0,'amd':2,'metis':3,'mtmetis':5}
def _load():
    global _lib,_tried
    if not _tried:
        _tried=True; L=native.load("sparse_apple")
        if L is not None:
            v=C.c_void_p; i=C.c_int; L.wl_factor.restype=v; L.wl_factor.argtypes=[i,v,v,v,i,i,i,i,v]; L.wl_message.restype=C.c_char_p; L.wl_solve.argtypes=[v,v,i]; L.wl_refactor.argtypes=[v,v]; L.wl_free.argtypes=[v]; L.wl_free.restype=None; _lib=L
    return _lib
class SingularMatrix(ArithmeticError): pass
class ElementPattern:
    """Sums of element matrices for vector valued linear elements: triangles T (nt,3), n nodes, 3 unknowns per node. assemble(E): E (nt,9,9), entry (3a+m,3b+k) belongs to the
    unknowns m at the node T[t,a] (row) and k at T[t,b] (column); returns a Blocks matrix, always with the same pattern."""
    def __init__(P,T,n):
        P.T=np.asarray(T); P.n=n; r=np.repeat(P.T,3,1).ravel().astype(np.int64); c=np.tile(P.T,(1,3)).ravel().astype(np.int64); u,inv=np.unique(c*n+r,return_inverse=True)
        P.ri=np.ascontiguousarray(u%n,dtype=np.int32); P.cp=np.ascontiguousarray(np.r_[0,np.cumsum(np.bincount(u//n,minlength=n))],dtype=np.int64); P.pos=np.ascontiguousarray(inv.ravel(),dtype=np.int32); P.K=_kernels()
    def assemble(P,E):
        cplx=np.iscomplexobj(E); E=np.ascontiguousarray(E,dtype=np.complex128 if cplx else np.float64); nb=len(P.ri)
        if P.K is not None: out=np.zeros((nb,9),E.dtype); P.K.hk_scatter(len(P.T),P.pos.ctypes.data,E.ctypes.data,2 if cplx else 1,out.ctypes.data)
        else:
            e=np.transpose(E.reshape(-1,3,3,3,3),(0,1,3,4,2)).reshape(-1,9); f=lambda q: np.bincount((9*P.pos[:,None].astype(np.int64)+np.arange(9)).ravel(),q.ravel(),9*nb).reshape(nb,9); out=f(e.real)+1j*f(e.imag) if cplx else f(e)
        return Blocks(P.cp,P.ri,out,3)
class Blocks:
    """matrix of bs x bs blocks in compressed column format, every block stored column by column"""
    def __init__(A,cp,ri,data,bs):
        A.cp,A.ri,A.data,A.bs=cp,ri,data,bs; A.n=(len(cp)-1)*bs; A.shape=(A.n,A.n); A.t=sp.bsr_matrix((data.reshape(-1,bs,bs),ri,cp),shape=A.shape).T.tocsr()
    def __matmul__(A,x): return A.t@x
    def norm(A): return abs(A.t).sum(1).max()
    def tocsc(A): return A.t.tocsc()
def _kernels():
    global _ker
    if _ker is None:
        L=native.load("hitchin_kernels"); v=C.c_void_p; l=C.c_long; i=C.c_int
        if L is not None:
            for f,a in((L.hk_corners,[l,v,v,v,v,v]),(L.hk_newton,[l,i,v,v,v,v,v,v,v,v]),(L.hk_gram,[l,i,v,v,v,v,v,v,i,v,v,v,v]),(L.hk_scatter,[l,v,v,i,v])): f.argtypes=a; f.restype=None
        _ker=(L,)
    return _ker[0]
_ker=None
class Factor:
    def __init__(F,A,kind='lu',order='metis',backend=None):
        F.h=None; F.kind=kind; F.lib=None if backend=='scipy' else _load(); F._take(A); st=C.c_int(0)
        if F.lib is None: F._superlu(); return
        F.h=F.lib.wl_factor(F.n//F.bs,F.cp.ctypes.data,F.ri.ctypes.data,F.v.ctypes.data,F.bs,int(F.cplx),KIND[kind],ORDER[order],C.byref(st)); F._status(st.value)
    def _take(F,A):
        """the pattern and the values which the solver gets; for symmetric kinds only the lower triangle"""
        if not isinstance(A,Blocks):
            A=sp.csc_matrix(A)
            if A.shape[0]!=A.shape[1]: raise ValueError("square matrix needed")
            A.sum_duplicates(); A.sort_indices(); cp,ri,v,bs=A.indptr,A.indices,A.data[:,None],1
        else: cp,ri,v,bs=A.cp,A.ri,A.data,A.bs
        F.A=A; F.bs=bs; F.n=A.shape[0]; F.cplx=np.iscomplexobj(v); F.dtype=np.complex128 if F.cplx else np.float64
        if F.kind!='lu': m=len(cp)-1; col=np.repeat(np.arange(m),np.diff(cp)); q=ri>=col; ri=ri[q]; v=v[q]; cp=np.r_[0,np.cumsum(np.bincount(col[q],minlength=m))]
        F.cp=np.ascontiguousarray(cp,dtype=np.int64); F.ri=np.ascontiguousarray(ri,dtype=np.int32); F.v=np.ascontiguousarray(v,dtype=F.dtype); F.nA=A.norm() if isinstance(A,Blocks) else abs(A).sum(1).max()
    def _status(F,s):
        m=F.lib.wl_message().decode(errors="replace")
        if s==0 and not m: return
        raise SingularMatrix("factorization failed (status %d) %s"%(s,m))
    def _superlu(F):
        try: F.lu=sla.splu(sp.csc_matrix(F.A.tocsc()),permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=.01 if F.kind=='lu' else 0.,options=dict(SymmetricMode=True))
        except RuntimeError as e: raise SingularMatrix(str(e))
    def update(F,A):
        """another matrix with the same pattern and type"""
        old=(F.n,F.bs,F.cplx,F.cp,F.ri); F._take(A)
        if old[:3]!=(F.n,F.bs,F.cplx) or not(np.array_equal(old[3],F.cp) and np.array_equal(old[4],F.ri)): raise ValueError("update needs a matrix with the same pattern and type")
        if F.h is None: F._superlu()
        else: F._status(F.lib.wl_refactor(F.h,F.v.ctypes.data))
        return F
    def _raw(F,B):
        if F.h is None: return F.lu.solve(np.asarray(B,dtype=F.dtype))
        X=np.array(B,dtype=F.dtype,order='F',copy=True)
        if F.lib.wl_solve(F.h,X.ctypes.data,1 if X.ndim==1 else X.shape[1]): F._status(0)
        return X
    def solve(F,b,tol=1e-11,refine=5):
        """relative residual |Ax-b|/(|A||x|+|b|) (largest entries) below tol, by refinement if needed; F.residual is what was reached. ArithmeticError if tol cannot be reached."""
        b=np.asarray(b)
        if np.iscomplexobj(b) and not F.cplx: return F.solve(b.real,tol,refine)+1j*F.solve(b.imag,tol,refine)
        if b.shape[0]!=F.n: raise ValueError("wrong length of the right side")
        x=F._raw(b); F.steps=0
        while True:
            r=b-F.A@x; F.residual=abs(r).max()/(F.nA*abs(x).max()+abs(b).max()+1e-300)
            if not np.isfinite(F.residual): raise SingularMatrix("no finite solution")
            if F.residual<=tol: return x
            if F.steps>=refine: raise ArithmeticError("residual %.1e, wanted %.1e"%(F.residual,tol))
            x=x+F._raw(r); F.steps+=1
    def __del__(F):
        if getattr(F,'h',None): F.lib.wl_free(F.h); F.h=None
def solve(A,b,**k): return Factor(A,**k).solve(b)
