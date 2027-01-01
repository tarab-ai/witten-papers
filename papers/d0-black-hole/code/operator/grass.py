# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Exterior algebra on n generators, even elements stored by degree as coefficient arrays (last axis = ordered subsets).
import numpy as np, itertools
from functools import lru_cache
class Gr:
    def __init__(s,n=16):
        s.n=n; s.sub={};s.idx={}
        for d in range(0,n+1,1):
            if d>10 and d not in(12,14,16): continue
            L=list(itertools.combinations(range(n),d)); m=np.array([sum(1<<i for i in c) for c in L],dtype=np.int64)
            s.sub[d]=m; t=np.full(1<<n,-1,dtype=np.int32); t[m]=np.arange(len(m)); s.idx[d]=t
        s.pop=np.array([bin(i).count('1') for i in range(1<<n)],dtype=np.int8)
    @lru_cache(None)
    def tab(s,p,q):
        a=s.sub[p][:,None];b=s.sub[q][None,:]; I,J=np.nonzero((a&b)==0); A=s.sub[p][I];B=s.sub[q][J]
        sg=np.zeros(len(I),dtype=np.int64)
        x=A>>1
        while x.any(): sg+=s.pop[x&B]; x=x>>1     # number of pairs (i in A) > (j in B)
        return I,J,s.idx[p+q][A|B],1.-2*(sg&1)
    def mul(s,x,y,p,q):   # x[...,C(n,p)] y[...,C(n,q)] with equal/broadcast leading axes
        I,J,K,sg=s.tab(p,q); v=x[...,I]*y[...,J]*sg; sh=v.shape[:-1]; v=v.reshape(-1,len(K)); N=len(s.sub[p+q])
        return np.array([np.bincount(K,weights=r.real,minlength=N)+(1j*np.bincount(K,weights=r.imag,minlength=N) if np.iscomplexobj(r) else 0) for r in v]).reshape(sh+(N,))
    def two(s,M):        # M[...,n,n] antisymmetric -> theta^T M theta
        iu=np.array(list(itertools.combinations(range(s.n),2))); return 2*M[...,iu[:,0],iu[:,1]]
