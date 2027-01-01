# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Curvature, first and second covariant derivative of ds^2 = h dw^2 + dr^2/h + r^2 dOmega_8, h = 1 - x/r^7, in the orthonormal frame e1=sqrt(h)dw, e2, e_i,
# at r=1 (x = (r0/r)^7), restricted to m sphere directions. Taylor arithmetic in (r-1); tensors are SO(8)-invariant, so the sphere connection drops out.
import numpy as np, sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
N=5
def mul(a,b): 
    o=np.zeros(np.broadcast(a[...,0],b[...,0]).shape+(N,),dtype=np.result_type(a,b))
    for i in range(N):
        for j in range(N-i): o[...,i+j]+=a[...,i]*b[...,j]
    return o
def power(p):   # r^p about r=1
    c=[1.]; 
    for i in range(1,N): c.append(c[-1]*(p-i+1)/i)
    return np.array(c)
def sqrt_(a): 
    s=np.zeros(N,complex); s[0]=np.sqrt(complex(a[0]))
    for n in range(1,N): s[n]=(a[n]-sum(s[i]*s[n-i] for i in range(1,n)))/(2*s[0])
    return s
def inv(a):
    s=np.zeros(N,complex); s[0]=1/a[0]
    for n in range(1,N): s[n]=-sum(a[i]*s[n-i] for i in range(1,n+1))/a[0]
    return s
ddr=lambda a:np.concatenate([a[...,1:]*np.arange(1,N),np.zeros(a.shape[:-1]+(1,))],axis=-1)
def data(x,m):
    D=2+m; X=x*power(-9.); h=-x*power(-7.); h[0]+=1; sh=sqrt_(h); R=np.zeros((D,)*4+(N,),complex)
    def put(a,b,c): R[a,b,a,b]=R[b,a,b,a]=c*X; R[a,b,b,a]=R[b,a,a,b]=-c*X
    put(0,1,28.)
    for i in range(2,D):
        put(0,i,-3.5);put(1,i,-3.5)
        for j in range(i+1,D): put(i,j,1.)
    hp=ddr(h); w1=-.5*mul(hp,inv(sh)); w2=-mul(sh,power(-1.))          # omega_{1,21}, omega_{i,2i}
    def D_(T):
        n=T.ndim-1; o=np.zeros((D,)+T.shape,complex); o[1]=mul(sh,ddr(T))
        for a in range(D):
            if a==1: continue
            w=w1 if a==0 else w2            # omega_{a,2a}=w, omega_{a,a2}=-w : (D_a V)_2 += w V_a, (D_a V)_a -= w V_2
            for i in range(n):
                t=np.moveaxis(T,i,0); z=np.zeros_like(t); z[1]=mul(w,t[a]); z[a]=-mul(w,t[1]); o[a]+=np.moveaxis(z,0,i)
        return o
    DR=D_(R); DDR=D_(DR); return R[...,0],DR[...,0],DDR[...,0]
def killing(x):  # unit vector K/|K| along e1 and D_aK_b/|K| (units r=1): K_1 = i sqrt((1-x)/x), D_2K_1 = -D_1K_2 = h'/2 * i/sqrt(x)
    return 1j*np.sqrt(complex((1-x)/x)), 3.5*1j*np.sqrt(complex(x))
if __name__=='__main__':
    from jets import curvact
    R,DR,DDR=data(.37,8); ein=np.einsum
    print('Ricci %.1e, D Ricci %.1e, DD Ricci %.1e'%tuple(np.abs(v).max() for v in (ein('abcb->ac',R),ein('mabcb->mac',DR),ein('mnabcb->mnac',DDR))))
    print('second Bianchi %.1e, [D,D]R-R.R %.1e, sizes %.1f %.1f %.1f'%(np.abs(DR+DR.transpose(1,2,0,3,4)+DR.transpose(2,0,1,3,4)).max(),np.abs(DDR-DDR.swapaxes(0,1)-curvact(R,R)).max(),np.abs(R).max(),np.abs(DR).max(),np.abs(DDR).max()))
    k1,a=killing(.37); D=10; A=np.zeros((D,D),complex); A[1,0]=a; A[0,1]=-a; K=np.zeros(D,complex);K[0]=k1
    # Lie derivative of DR along K: K^m D_m T + sum_i (D_{a_i} K_m) T_..m.. = 0 ; fixes the sign of D_aK_b relative to K
    for sg in (1,-1):
        L=ein('m,mnabcd->nabcd',K,DDR)
        for i in range(5): L=L+sg*np.moveaxis(np.tensordot(A,DR,axes=(1,i)),0,i)
        print('Lie derivative of DR along K with sign %+d of D_aK_b: %.1e'%(sg,np.abs(L).max()))
