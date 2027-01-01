# Context (true and complete): pure mathematics and mathematical physics.
# Curvature, D R, D D R and Killing data of metrics N(r)^2 dr^2 + sum a_i(r)^2 (sigma^i)^2, d sigma^i = -(1/2) C^i_jk sigma^j sigma^k, in the orthonormal
# frame e^0 = N dr, e^i = a_i sigma^i. Radial functions are Taylor polynomials (ORD terms) about the point; frame derivatives act only on r.
import numpy as np, sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
ORD=5; ein=lambda *a:np.einsum(*a,optimize=True)
def tm(a,b):
    o=np.zeros(np.broadcast(a[...,0],b[...,0]).shape+(ORD,),dtype=np.result_type(a,b))
    for i in range(ORD):
        for j in range(ORD-i): o[...,i+j]+=a[...,i]*b[...,j]
    return o
def tpow(a,p):        # a^p, a[0]!=0
    o=np.zeros(ORD,dtype=np.result_type(a,float)); o[0]=a[0]**p
    for n in range(1,ORD): o[n]=sum((p*i-(n-i))*a[i]*o[n-i] for i in range(1,n+1))/(n*a[0])
    return o
X=lambda r:np.array([r,1.]+[0]*(ORD-2),float)          # the function r
cst=lambda c:np.array([c]+[0.]*(ORD-1))
ddr=lambda a:np.concatenate([a[...,1:]*np.arange(1,ORD),np.zeros(a.shape[:-1]+(1,))],axis=-1)
def jets(Nf,a,C):
    """Nf: Taylor of N; a: list of Taylor a_i; C[i,j,k] structure constants. returns R,DR,DDR at the point, and om (Taylor) with om[c,a,b]=omega_{ab}(e_c)."""
    n=len(a); D=n+1; Ni=tpow(Nf,-1); ai=[tpow(x,-1) for x in a]
    # de^a = -1/2 c^a_bc e^b e^c
    c=np.zeros((D,D,D,ORD))
    for i in range(n):
        h=tm(tm(ddr(a[i]),ai[i]),Ni); c[i+1,0,i+1]-=h; c[i+1,i+1,0]+=h
        for j in range(n):
            for k in range(n):
                if C[i,j,k]: c[i+1,j+1,k+1]+=C[i,j,k]*tm(a[i],tm(ai[j],ai[k]))
    # omega_{ab}(e_c) = 1/2 ( c_{abc}' ) : torsion free: de^a = - omega^a_b e^b
    om=.5*(np.einsum('abcz->cabz',c)*-1+np.einsum('bacz->cabz',c)+np.einsum('cabz->cabz',c))
    def cov(T):
        m=T.ndim-1; o=np.zeros((D,)+T.shape); o[0]=tm(Ni.reshape((1,)*m+(ORD,)),ddr(T))
        for i in range(m):    # (D_c T)_..a.. = e_c T - omega_{ba}(e_c) T_..b.. ; D_c V_a = e_c V_a + omega_{ab}(e_c) V_b
            t=np.moveaxis(T,i,0); z=np.zeros((D,)+t.shape)
            for p in range(ORD):
                for q in range(ORD-p): z[...,p+q]+=np.tensordot(om[...,p],t[...,q],axes=(2,0))
            o+=np.moveaxis(z,1,i+1)
        return o
    # Riemann: R^a_b = d om^a_b + om^a_c om^c_b ; components on (e_m,e_n); convention [D_m,D_n]V_a = R_mnab V_b
    dom=np.zeros((D,D,D,D,ORD)); dom[0]=tm(Ni.reshape(1,1,1,ORD),ddr(om)); dom=dom-dom.swapaxes(0,1)
    R=dom.copy()
    for p in range(ORD):
        for q in range(ORD-p):
            R[...,p+q]+=ein('mac,ncb->mnab',om[...,p],om[...,q])-ein('nac,mcb->mnab',om[...,p],om[...,q])-ein('cmn,cab->mnab',c[...,p],om[...,q])
    DR=cov(R); DDR=cov(DR); jets.cov=cov; jets.om=om
    return R[...,0],DR[...,0],DDR[...,0]
def check(R,DR,DDR,name=''):
    from jets import curvact
    e=lambda x:float(np.abs(x).max()); DK=DDR-DDR.swapaxes(0,1)-curvact(R,R)
    return '%s size %.2g: Ricci %.0e, pair symmetry %.0e, first Bianchi %.0e, second Bianchi %.0e, [D,D]R-R.R %.0e'%(name,e(R),e(ein('abcb->ac',R)),e(R-R.transpose(2,3,0,1)),e(R+R.transpose(0,2,3,1)+R.transpose(0,3,1,2)),e(DR+DR.transpose(1,2,0,3,4)+DR.transpose(2,0,1,3,4)),e(DK))
def killing(Kv,cov_om):   # Kv: Taylor components K_a; returns D_aK_b at the point
    return jets.cov(Kv)[...,0]
def levi3():
    C=np.zeros((3,3,3))
    for i,j,k in ((0,1,2),(1,2,0),(2,0,1)): C[i,j,k]=1;C[i,k,j]=-1
    return C
def eguchi_hanson(r,a=1.):
    x=X(r); f=cst(1.)-a**4*tpow(x,-4); s=tpow(f,.5); J=jets(tpow(f,-.5),[x/2,x/2,tm(x,s)/2],levi3())
    K=np.zeros((4,ORD)); K[3]=tm(x,s)/2; return J,K[...,0],killing(K,None)     # K = vector dual to sigma^3
def taub_nut(r,n=.5):      # r>n ; K = d_tau direction (triholomorphic), dual to sigma^3
    x=X(r); f=tm(x-cst(n),tpow(x+cst(n),-1)); A=tpow(tm(x,x)-cst(n*n),.5); s=tpow(f,.5)
    J=jets(tpow(f,-.5),[A,A,2*n*s],levi3()); K=np.zeros((4,ORD)); K[3]=2*n*s; return J,K[...,0],killing(K,None)
if __name__=='__main__':
    for nm,f in (('Eguchi-Hanson',eguchi_hanson),('Taub-NUT',taub_nut)):
        for r in (1.3,2.1):
            J,K,A=f(r); print(check(*J,name='%s r=%.1f'%(nm,r)))
            R,DR,DDR=J; L=ein('m,mnabcd->nabcd',K,DDR)
            for i in range(5): L=L+np.moveaxis(np.tensordot(A,DR,axes=(1,i)),0,i)
            sd=[float('%.1e'%abs(R[0,1]+s*R[2,3]).max()) for s in (1,-1)]; T=[float('%.1e'%abs(A[0,3]+s*A[1,2])) for s in (1,-1)]
            print('   DK antisymmetric %.0e, Lie derivative of DR %.0e ; R_01+-R_23: %s ; (DK)_03+-(DK)_12: %s  (DK)_03=%.4f'%(abs(A+A.T).max(),abs(L).max(),sd,T,A[0,3]))
