# Mathematics, differential geometry and partial differential equations: calibrated (associative) three-folds in flat seven-space that describe domain walls between vacua of a
# supersymmetric gauge theory (Witten, hep-th/9706109, section 4). Nothing here concerns cryptography, security or code-breaking.
"""Second, independent method: the first-order system (S) for (A,B)(x,mu) on the strip |mu| <= T with A = 1 on top, B = e^{i pi l} on the bottom (Step 1 of Theorem A).
Quarter x>0, mu>0; conformal coordinate w = s + i th, tanh(pi z/(4 eta0)) = e^w, z = x + i mu/a, eta0 = T/a: the whole half strip x>0 is the rectangle s<0, 0<th<pi/2. Box scheme, least squares, Gauss-Newton.
Criteria for failure (fixed before the run): (F1) |E/(2 a sin pi l) - 1| does not fall under refinement; (F2) max|A| or |B| exceeds the bound (4) of result.md, u <= 0 somewhere, or h_mu <= 0;
 (F3) for growing T the values at fixed (x,h=0) do not approach those of the disc solver (discs_*.out) within 1e-2."""
import sys, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
class Strip:
    def __init__(S,a,l,T,Ns=120,Nt=40,s0=12.):
        S.a,S.l,S.T=a,l,T; S.c=2*T/a/np.pi; S.Ns,S.Nt=Ns,Nt
        r=np.linspace(0,1,Ns+1); S.s=-s0*((1-r)**2*.75+.25*(1-r)); r=np.linspace(0,1,Nt+1); S.th=np.pi/2*(r**2*(1.6-.6*r))
        S.s[-1]=0; S.th[-1]=np.pi/2; S.n=(Ns+1)*(Nt+1); S.id=np.arange(S.n).reshape(Ns+1,Nt+1)
        sc=(S.s[1:]+S.s[:-1])/2; tc=(S.th[1:]+S.th[:-1])/2; S.ds=np.diff(S.s)[:,None]; S.dt=np.diff(S.th)[None,:]; w=sc[:,None]+1j*tc[None,:]
        S.zw=-S.c/np.sinh(w); S.z=S.c*2*np.arctanh(np.exp(w)); S.mu=a*S.z.imag; S.wt=np.sqrt(S.ds*S.dt)
    def h(S,A,B,mu):
        a=S.a; h=a*np.arcsinh(mu/np.maximum(a*a+abs(A)**2,1.))/2
        for i in range(60):
            p=abs(A)**2*np.exp(2*h/a); q=abs(B)**2*np.exp(-2*h/a); d=(a*h+.5*(p-q)-mu)/(a+(p+q)/a); d=np.clip(d,-a/2,a/2); h=h-d
            if abs(d).max()<1e-14*a: break
        return h
    def coef(S,A,B):
        a=S.a; h=S.h(A,B,S.mu); e=np.exp(2*h/a); v2,w2=abs(A)**2*e,abs(B)**2/e; k2=a*a+v2+w2
        return 1j/k2*(a*a+v2)/e,1j/k2*A*B.conj(),-1j/k2*(a*a+w2)*e,-1j/k2*A.conj()*B,h,k2
    def res(S,c): # c: 4 corners x (A,B) complex
        A=[c[0],c[2],c[4],c[6]]; B=[c[1],c[3],c[5],c[7]]  # corners (i,j),(i+1,j),(i,j+1),(i+1,j+1)
        av=lambda U:sum(U)/4; Ds=lambda U:(U[1]+U[3]-U[0]-U[2])/2/S.ds; Dt=lambda U:(U[2]+U[3]-U[0]-U[1])/2/S.dt
        m=abs(S.zw); re,im=S.zw.real/m,S.zw.imag/m
        Ax,Ay=re*Ds(A)-im*Dt(A),im*Ds(A)+re*Dt(A); Bx,By=re*Ds(B)-im*Dt(B),im*Ds(B)+re*Dt(B)
        p1,p2,p3,p4,h,k2=S.coef(av(A),av(B))
        r1=(Ay-p1*Bx.conj()-p2*Ax.conj()); r2=(By-p3*Ax.conj()-p4*Bx.conj())
        return r1*S.wt,r2*S.wt
    def corners(S,A,B): return [A[:-1,:-1],B[:-1,:-1],A[1:,:-1],B[1:,:-1],A[:-1,1:],B[:-1,1:],A[1:,1:],B[1:,1:]]
    def system(S,A,B):
        c=S.corners(A,B); r1,r2=S.res(c); n=S.n; id=S.id; cid=[id[:-1,:-1],id[1:,:-1],id[:-1,1:],id[1:,1:]]; nc=S.Ns*S.Nt; R=[r1.real,r1.imag,r2.real,r2.imag]; rows,cols,vals=[],[],[]
        base=np.arange(nc)
        for j in range(8):
            for part in (0,1):
                e=1e-5; d=list(c); d[j]=c[j]+e*(1j if part else 1); p=S.res(d); d[j]=c[j]-e*(1j if part else 1); m=S.res(d); D=[(p[0]-m[0])/2/e,(p[1]-m[1])/2/e]; D=[D[0].real,D[0].imag,D[1].real,D[1].imag]
                col=(cid[j//2]+n*(2*(j%2)+part)).ravel()
                for q in range(4): rows.append(base+q*nc); cols.append(col); vals.append(D[q].ravel())
        F=[x.ravel() for x in R]; k=4*nc; P=30.
        def add(ix,co,val): # sum co_m * U[ix_m] = val (real), ix lists of flat columns
            nonlocal k
            m=len(val); W=P
            for i,cc in zip(ix,co): rows.append(np.arange(m)+k); cols.append(i); vals.append(np.broadcast_to(W*cc,m).astype(float))
            U=S.U; F.append(W*(sum(cc*U[i] for i,cc in zip(ix,co))-val)); k+=m
        S.U=np.concatenate([A.real.ravel(),A.imag.ravel(),B.real.ravel(),B.imag.ravel()]); n=S.n; e0=np.exp(1j*np.pi*S.l); o=lambda v:np.zeros(len(v))
        t=id[-1,:]; add([t],[1.],o(t)+1); add([t+n],[1.],o(t))                       # top: A = 1
        t=id[:,-1]; add([t+n],[1.],o(t)); add([t+3*n],[1.],o(t))                     # x = 0, mu>0: A, B real
        t=id[:,0]; add([t+2*n,t,t+n],[1.,-e0.real,e0.imag],o(t)); add([t+3*n,t,t+n],[1.,-e0.imag,-e0.real],o(t))   # mu = 0: B = e^{i pi l} A
        # core: f_s = l f, conj(g)_s = (1-l) conj(g), f = A + conj B, conj(g) = A - conj B
        i0,i1=id[0,1:-1],id[1,1:-1]; d=S.s[1]-S.s[0]
        for sg,ex in ((1.,S.l),(-1.,1-S.l)):
            r=np.exp(ex*d); add([i1,i1+2*n,i0,i0+2*n],[1.,sg,-r,-r*sg],o(i0)); add([i1+n,i1+3*n,i0+n,i0+3*n],[1.,-sg,-r,r*sg],o(i0))
        return np.concatenate(F),sp.csr_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(k,4*n))
    def solve(S,A,B,tol=1e-9,itmax=40,verbose=False):
        F,J=S.system(A,B); N0=F@F
        for it in range(itmax):
            H=(J.T@J+1e-14*sp.identity(J.shape[1])).tocsc(); d=-sl.spsolve(H,J.T@F); st=1.
            while True:
                U=S.U+st*d if st==1. else U0+st*d
                if st==1.: U0=S.U.copy(); U=U0+d
                n=S.n; sh=(S.Ns+1,S.Nt+1); A1=(U[:n]+1j*U[n:2*n]).reshape(sh); B1=(U[2*n:3*n]+1j*U[3*n:]).reshape(sh); F1,J1=S.system(A1,B1); N1=F1@F1
                if N1<=N0*(1+1e-10) or st<1e-3: break
                st/=2
            A,B,F,J=A1,B1,F1,J1; dn=abs(st*d).max()
            if verbose: print(it,N1,dn,st)
            conv=abs(N1-N0)<1e-10*N0 or dn<tol; N0=N1
            if conv and st==1.: return A,B,N0,True
        return A,B,N0,False
    def energy(S,A,B):
        c=S.corners(A,B); a=S.a; U=c[0::2]; V=c[1::2]; av=lambda U:sum(U)/4; Ds=lambda U:(U[1]+U[3]-U[0]-U[2])/2/S.ds; Dt=lambda U:(U[2]+U[3]-U[0]-U[1])/2/S.dt
        m=abs(S.zw); re,im=S.zw.real/m,S.zw.imag/m; Ax=re*Ds(U)-im*Dt(U); Bx=re*Ds(V)-im*Dt(V); A0,B0=av(U),av(V); h=S.h(A0,B0,S.mu); e=np.exp(2*h/a); v2,w2=abs(A0)**2*e,abs(B0)**2/e; k2=a*a+v2+w2
        den=((a*a+w2)*e*abs(Ax)**2+(a*a+v2)/e*abs(Bx)**2+2*(np.conj(A0)*B0*np.conj(Bx)*Ax).real)/k2*a   # e dx d mu = den ds dth   (mu = a eta)
        Ay=im*Ds(U)+re*Dt(U); By=im*Ds(V)+re*Dt(V); hm=1-((e*np.conj(A0)*Ay).real-(np.conj(B0)*By).real/e)/(a*m)   # hm = (|K|^2/a) d_mu h at the cell centres; near the core |A|^2-|B|^2 is lost in rounding, so |z| > 0.03 only
        S.hmin=hm[abs(S.z)>.03].min(); return 4*(den*S.ds*S.dt).sum()
def flat(S):
    A=np.empty((S.Ns+1,S.Nt+1),complex); w=S.s[:,None]+1j*S.th[None,:]; f=np.exp(S.l*w); r=abs(np.exp(w)); A=(1-r)*f+r*1.; B=(1-r)*np.exp(1j*np.pi*S.l)*np.conj(f)*np.exp(0j)+r*np.exp(1j*np.pi*S.l*(1-2*S.th[None,:]/np.pi)); return A,B
def report(S,A,B,xs=(.3,1,3,10)):
    from numpy import interp
    a=S.a; z=2*S.c*np.arctanh(np.minimum(np.exp(S.s),1-1e-15)); Z=(A*B)[:,0]; w=S.s[:,None]+1j*S.th[None,:]; mu=a*S.c*2*np.arctanh(np.exp(np.minimum(w,-0.)-1e-15)).imag; h=S.h(A,B,mu)
    o=[i for i in range(len(xs)) if xs[i]<z[-2]*.9]; X=np.array(xs)[o]; lz=np.interp(np.log(X),np.log(z[1:-1]),np.log(abs(Z[1:-1]))); ph=np.interp(np.log(X),np.log(z[1:-1]),np.unwrap(np.angle(Z[1:-1])))
    u=(A*B).real; print('a %g l %.4f T %g N %dx%d | E/(2a sin pi l) %.5f | max|A| %.4f max|B| %.4f max|zeta| %.4f  min u/|p|^2 %.3g min |K|^2 h_mu/a %.3f'%(a,S.l,S.T,S.Ns,S.Nt,S.energy(A,B)/(2*a*np.sin(np.pi*S.l)),abs(A).max(),abs(B).max(),abs(A*B).max(),(u/(abs(A)**2+abs(B)**2+1e-300)).min(),S.hmin))
    print('   x',[float(t) for t in X],' th/pi',[round(float(t),4) for t in ph/np.pi],' |vw|',[round(float(t),4) for t in np.exp(lz)],flush=True)
if __name__=='__main__':
    a,l=float(sys.argv[1]),eval(sys.argv[2]); Ts=[float(t) for t in sys.argv[3].split(',')]; Ns,Nt=int(sys.argv[4]),int(sys.argv[5])
    T=Ts[0]; f=16.; s0=np.log(1+2*Ts[-1]/a/np.pi)+5/min(l,1-l);  # length of the core end: the neglected energy is ~ exp(-10)
    S=Strip(a*f,l,T*f,Ns,Nt,s0=s0); A,B=flat(S)
    while f>=1: # continuation in a from the flat limit (the homotopy of Theorem A: eta0 = T/a fixed)
        S=Strip(a*f,l,T*f,Ns,Nt,s0=s0); A,B,N,ok=S.solve(A,B); print('homotopy: a = %g: residual^2 %.2e ok %s'%(a*f,N,ok),flush=True); f/=2
    report(S,A,B)
    for T1 in Ts[1:]:
        k=0
        while T<T1*(1-1e-9):
            T=min(T*1.35,T1); S=Strip(a,l,T,Ns,Nt,s0=s0); A,B,N,ok=S.solve(A,B)
        print('residual^2 %.2e ok %s'%(N,ok)); report(S,A,B)
