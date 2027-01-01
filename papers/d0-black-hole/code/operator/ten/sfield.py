# Context (true and complete): pure mathematics and mathematical physics.
# Superfields in normal coordinates: components x monomials in 16 Theta x Taylor coefficients in r. Python layer over sf.c.
import numpy as np, ctypes, itertools
_l=ctypes.CDLL(__file__.rsplit('/',2)[0]+'/build/libsf2.dylib'); _P=ctypes.c_void_p
class CF(ctypes.Structure): _fields_=[('ptr',_P),('mono',_P),('val',_P),('nt',ctypes.c_int)]
_l.bil.restype=_P; _l.bil.argtypes=[ctypes.c_int,_P,_P,ctypes.c_int,_P,_P,_P,_P,ctypes.c_int,ctypes.c_int,ctypes.c_double]
_l.lcomb.restype=_P; _l.lcomb.argtypes=[_P,ctypes.c_int,_P,_P,_P,_P,ctypes.c_int,ctypes.c_int,ctypes.c_double]
_l.nnz.restype=ctypes.c_int64; _l.nnz.argtypes=[_P]; _l.fetch.argtypes=[_P,_P,_P,_P]; _l.init()
EPS=1e-15
class Sp:   # one degree of a field
    def __init__(s,nc,ptr,mono,val): s.nc=nc; s.ptr=ptr; s.mono=mono; s.val=val
    nt=property(lambda s:s.val.shape[1])
    def cf(s): return CF(s.ptr.ctypes.data,s.mono.ctypes.data,s.val.ctypes.data,s.val.shape[1])
    def comp(s): return np.repeat(np.arange(s.nc),np.diff(s.ptr))
def build(nc,comp,mono,val):    # sum duplicates
    if len(comp)==0: return Sp(nc,np.zeros(nc+1,np.int64),np.zeros(0,np.uint16),np.zeros((0,val.shape[1])))
    key=comp.astype(np.int64)*65536+mono; u,inv=np.unique(key,return_inverse=True); v=np.zeros((len(u),val.shape[1])); np.add.at(v,inv,val)
    mx=np.abs(v).max(0); keep=(np.abs(v)>EPS*mx).any(1); u=u[keep]; v=v[keep]; c=u//65536
    return Sp(nc,np.concatenate([[0],np.cumsum(np.bincount(c,minlength=nc))]).astype(np.int64),(u%65536).astype(np.uint16),v)
_pc=np.array([bin(i).count('1') for i in range(65536)])
def _lc(Fs,nc,kf,ia,ic,cf,nt):
    d=next((int(_pc[f.mono[0]]) for f in Fs if len(f.mono)),None)
    if d is None: return Sp(nc,np.zeros(nc+1,np.int64),np.zeros(0,np.uint16),np.zeros((0,nt)))
    if (ic[1:]<ic[:-1]).any(): o=np.argsort(ic,kind='stable'); kf,ia,ic,cf=kf[o],ia[o],ic[o],cf[o]
    kf=np.ascontiguousarray(kf,np.int32); ia=np.ascontiguousarray(ia,np.int32); cf=np.ascontiguousarray(cf,float); tp=np.concatenate([[0],np.cumsum(np.bincount(ic,minlength=nc))]).astype(np.int64)
    FA=(CF*len(Fs))(*[f.cf() for f in Fs]); h=_l.lcomb(ctypes.addressof(FA),nc,tp.ctypes.data,kf.ctypes.data,ia.ctypes.data,cf.ctypes.data,d,nt,EPS)
    n=_l.nnz(h); ptr=np.zeros(nc+1,np.int64); mono=np.zeros(n,np.uint16); val=np.zeros((n,nt)); _l.fetch(h,ptr.ctypes.data,mono.ctypes.data,val.ctypes.data); return Sp(nc,ptr,mono,val)
def add(*terms,nt=None):        # sum of c*Sp
    terms=[(c,t) for c,t in terms if t is not None]
    if not terms: return None
    nt=nt or min(t.nt for _,t in terms); nc=terms[0][1].nc; K=len(terms); i=np.repeat(np.arange(nc),K)
    return _lc([t for _,t in terms],nc,np.tile(np.arange(K),nc),i,i,np.tile([float(c) for c,_ in terms],nc),nt)
def const(arr,nt=1):            # constant or Taylor (last axis) field of degree 0
    a=np.asarray(arr,float).reshape(-1,nt); nz=np.abs(a).max(1)>0; return Sp(len(a),np.concatenate([[0],np.cumsum(nz)]).astype(np.int64),np.zeros(nz.sum(),np.uint16),a[nz])
class Trip:
    def __init__(s,nc,ia,ib,ic,cf):
        o=np.argsort(ic,kind='stable'); s.nc=nc; s.ia=ia[o].astype(np.int32); s.ib=ib[o].astype(np.int32); s.cf=cf[o].astype(float); s.ptr=np.concatenate([[0],np.cumsum(np.bincount(ic,minlength=nc))]).astype(np.int64)
def trip(spec,size,const_=None,coef=1.):
    """spec 'ma,mb->ab' ; const_=(tensor,'abc'). size: dict letter->dimension."""
    ab,o=spec.split('->'); A,B=ab.split(','); L=list(dict.fromkeys(A+B+o)); 
    if const_ is not None:
        T,ix=const_; nz=np.nonzero(T); w=T[nz]; free=[l for l in L if l not in ix]; n=len(w); nf=int(np.prod([size[l] for l in free])) if free else 1
        val={l:np.repeat(z,nf) for l,z in zip(ix,nz)}; cf=np.repeat(w,nf)
        if free:
            g=np.indices([size[l] for l in free]).reshape(len(free),-1)
            for l,x in zip(free,g): val[l]=np.tile(x,n)
    else:
        g=np.indices([size[l] for l in L]).reshape(len(L),-1); val=dict(zip(L,g)); cf=np.ones(g.shape[1])
    def idx(s_):
        r=np.zeros(len(cf),np.int64)
        for l in s_: r=r*size[l]+val[l]
        return r
    return Trip(int(np.prod([size[l] for l in o])) if o else 1,idx(A),idx(B),idx(o),coef*cf)
def bil(A,B,tr,d,nt,pairs=None):
    n=len(tr.ia)
    if tr.nc<16 and n>64:          # few output components: split the list for the threads, then add
        if not hasattr(tr,'sp'):
            ic=np.repeat(np.arange(tr.nc),np.diff(tr.ptr)); q=min(120,n//4); j=(np.arange(n)*q)//n; key=ic*q+j; u,inv=np.unique(key,return_inverse=True)
            tr.sp=Trip(len(u),tr.ia,tr.ib,inv,tr.cf); tr.spc=u//q
        x=bil_(A,B,tr.sp,d,nt,pairs); return None if x is None else lmap(x,np.arange(len(tr.spc)),tr.spc,np.ones(len(tr.spc)),tr.nc)
    return bil_(A,B,tr,d,nt,pairs)
def bil_(A,B,tr,d,nt,pairs=None):      # sum over degree splits; A,B dicts degree->Sp
    ps=[(a,d-a) for a in A if (d-a) in B and A[a] is not None and B[d-a] is not None and len(A[a].mono) and len(B[d-a].mono)] if pairs is None else [p for p in pairs if p[0] in A and p[1] in B]
    if not ps: return None
    FA=(CF*len(ps))(*[A[a].cf() for a,_ in ps]); FB=(CF*len(ps))(*[B[b].cf() for _,b in ps])
    h=_l.bil(len(ps),ctypes.addressof(FA),ctypes.addressof(FB),tr.nc,tr.ptr.ctypes.data,tr.ia.ctypes.data,tr.ib.ctypes.data,tr.cf.ctypes.data,d,nt,EPS)
    n=_l.nnz(h); ptr=np.zeros(tr.nc+1,np.int64); mono=np.zeros(n,np.uint16); val=np.zeros((n,nt)); _l.fetch(h,ptr.ctypes.data,mono.ctypes.data,val.ctypes.data); return Sp(tr.nc,ptr,mono,val)
def lmap(A,ia,ic,cf,nc):        # out[ic]+=cf*A[ia], sparse linear map on components
    if A is None: return None
    ia=np.asarray(ia,np.int64); ic=np.asarray(ic,np.int64); cf=np.asarray(cf,float); z=(np.diff(A.ptr)[ia]>0)&(cf!=0)
    return _lc([A],nc,np.zeros(int(z.sum()),np.int32),ia[z],ic[z],cf[z],A.nt)
def ddr(A):
    if A is None: return None
    return Sp(A.nc,A.ptr,A.mono,A.val[:,1:]*np.arange(1,A.nt))
def cut(A,nt): return None if A is None else Sp(A.nc,A.ptr,A.mono,np.ascontiguousarray(A.val[:,:nt]))
def maxabs(A): return 0. if A is None or len(A.val)==0 else np.abs(A.val).max(0)
def dense(A):  # comp x monomials (uint16 index) at Taylor order 0, dictionary form for tests
    return {} if A is None else {(c,m):v for c,m,v in zip(A.comp(),A.mono,A.val[:,0])}
