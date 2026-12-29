# Context (true and complete): mathematical physics; low spectrum of the undeformed k=2 model on Spin(8)-invariant states in a ball r<R, for each value n of the charge carried by chi (n=(N_f-j)/2 for Lambda^j of the vector of Spin(2N_f)). Slow-variable discretisation in r, p-finite elements in two angles. No cryptography.
import sys, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, scipy.linalg as sl, time
n=int(sys.argv[1]); Rs=[float(x) for x in sys.argv[2].split(',')]; nch=int(sys.argv[3]); dr=float(sys.argv[4]); p=int(sys.argv[5]) if len(sys.argv)>5 else 6; ref=int(sys.argv[6]) if len(sys.argv)>6 else 0
Z=np.load(str(__import__('pathlib').Path(__file__).resolve().parent / 'k2ops.npz'))
m,j,C1,C2,Yx,Y1,Y2=[Z[q] for q in ('m','j','C1','C2','Yxi','Y1','Y2')]; g=float(Z['gxi'])
ev,U=np.linalg.eigh(m+np.sqrt(2)*j)
rot=lambda O:U.conj().T@O@U
m,j,C1,C2,Yx,Y1,Y2=map(rot,(m,j,C1,C2,Yx,Y1,Y2))
md=np.round(np.diag(m).real).astype(int); jd=np.round(np.diag(j).real).astype(int)
assert abs(m-np.diag(md)).max()<1e-9 and abs(j-np.diag(jd)).max()<1e-9
J=jd+n; keep=np.where((md+J)%2==0)[0]
off=np.where((md+J)%2!=0)[0]
if len(keep)==0: print("n",n,": no Spin(8)-invariant gauge-invariant states (all 32 components excluded by the stabiliser)"); sys.exit()
if len(off): assert max(abs(O[np.ix_(keep,off)]).max() for O in (C1,C2,Yx,Y1,Y2))<1e-9
sel=np.ix_(keep,keep); C1,C2,Yx,Y1,Y2=[O[sel] for O in (C1,C2,Yx,Y1,Y2)]; md=md[keep]; J=J[keep]; nc=len(keep)
Yx=Yx+g*np.diag(J)
# 1D elements
def refine(b,k):
    for _ in range(k): b=sorted(set(list(b)+[(x+y)/2 for x,y in zip(b[:-1],b[1:])]))
    return np.array(b)
bchi=refine(np.array([0,.06,.16,.34,.56,np.pi/4]),ref)
beta=refine(np.array([-np.pi/2,-1.35,-.95,-.55,-.25,-.09,0,.09,.25,.55,.95,1.35,np.pi/2]),ref)
gl=np.polynomial.legendre
xg,wg=gl.leggauss(p+6)
# nodal basis on GLL nodes
def gll(p):
    c=np.zeros(p+1);c[p]=1; d=gl.legder(c); x=np.concatenate([[-1],np.sort(gl.legroots(d).real),[1]]); return x
xn=gll(p); Vn=np.vander(xn,p+1,increasing=True); inv=np.linalg.inv(Vn)
B=np.vander(xg,p+1,increasing=True)@inv; dB=np.stack([k*xg**(k-1) if k else 0*xg for k in range(p+1)],1)@inv
def mats(br,f,deriv=False):
    N=(len(br)-1)*p+1; M=np.zeros((N,N))
    for e,(a,b) in enumerate(zip(br[:-1],br[1:])):
        h=(b-a)/2; x=a+h*(xg+1); b_=dB/h if deriv else B
        M[e*p:e*p+p+1,e*p:e*p+p+1]+=(b_*(wg*h*f(x))[:,None]).T@b_
    return sp.csr_matrix(M)
s,c=np.sin,np.cos
wc=lambda x:(s(x)*c(x))**6*c(2*x); we=lambda q:(lambda y:c(y)**q)
Xm=mats(bchi,wc); Xk=mats(bchi,wc,True); X1=mats(bchi,lambda x:wc(x)/c(x)**2); X2=mats(bchi,lambda x:wc(x)/s(x)**2)
Xa=mats(bchi,lambda x:wc(x)/c(2*x)**2); Xb=mats(bchi,lambda x:wc(x)/c(2*x)**2*s(2*x)); Xc=mats(bchi,lambda x:wc(x)*c(x)); Xs=mats(bchi,lambda x:wc(x)*s(x)); Xv=mats(bchi,lambda x:wc(x)*(s(x)*c(x))**2)
Em=mats(beta,we(15)); Ek=mats(beta,we(15),True); E13=mats(beta,we(13)); Es=mats(beta,lambda y:c(y)**15*s(y)); Ec=mats(beta,we(16)); Ev1=mats(beta,lambda y:c(y)**17*s(y)**2); Ev2=mats(beta,we(19))
I=sp.identity(nc,format='csr'); cs=lambda M:sp.csr_matrix(np.where(abs(M)>1e-12,M,0))
K3=lambda a,b,d:sp.kron(sp.kron(a,b,format='csr'),d,format='csr')
# free dofs: Dirichlet at chi=pi/4 for components with m+J!=0
Nx,Ne=Xm.shape[0],Em.shape[0]
mask=np.ones((Nx,Ne,nc),bool); mask[-1,:,(md+J)!=0]=False
free=np.where(mask.ravel())[0]
red=lambda M:M[free][:,free].tocsc()
MM=red(K3(Xm,Em,I))
d1=np.diag((md**2+J**2).astype(float)); d2=np.diag((2*md*J).astype(float))
# the matrix element with 1/cos^2(2chi) of the regular components: use (m+J)^2-2mJ(1-sin) to avoid cancellation
Xd=mats(bchi,lambda x:wc(x)*(1-s(2*x))/c(2*x)**2); dreg=np.diag(((md+J)**2).astype(float))
KL=red(K3(Xm,Ek,I)+K3(Xk,E13,I)+K3(X1,E13,cs(C1))+K3(X2,E13,cs(C2))+K3(Xa,E13,cs(dreg))-K3(Xd,E13,cs(d2)))
VV=red(K3(Xm,Ev1,I)+K3(Xv,Ev2,I)); YY=red(K3(Xm,Es,cs(Yx))+K3(Xc,Ec,cs(Y1))+K3(Xs,Ec,cs(Y2)))
print("n",n,"components",nc,"dofs",len(free),"nch",nch,"dr",dr,"p",p,"ref",ref,flush=True)
def solve(x):
    A=(KL/(2*x*x)+x**4*VV+x*YY).tocsc(); sig=-28/x**2-2
    lu=sla.splu((A-sig*MM).tocsc(),permc_spec='MMD_AT_PLUS_A',options=dict(SymmetricMode=True),diag_pivot_thresh=0.0)
    op=sla.LinearOperator(A.shape,matvec=lu.solve,dtype=complex)
    w,v=sla.eigsh(A,k=nch,M=MM,sigma=sig,which='LM',OPinv=op); o=np.argsort(w); return w[o],v[:,o]
if __name__=="__main__":
    Rmax=max(Rs); Np=int(round(Rmax/dr))-1; r=dr*np.arange(1,Np+1); t0=time.time()
    from multiprocessing import get_context
    np_=int(sys.argv[7]) if len(sys.argv)>7 else 8
    with get_context('fork').Pool(np_) as P: out=P.map(solve,list(r)[::-1],chunksize=1)[::-1]
    E=[o[0] for o in out]; F=[o[1] for o in out]
    for x,w in zip(r,E):
        if int(round(x/dr))%5==0: print("r=%.2f"%x,"U_ad+28/r^2:",np.round(w[:6]+28/x**2,4),flush=True)
    print("t=%.0f"%(time.time()-t0),flush=True)
    MF=[MM@v for v in F]
    for R in Rs:
        N=int(round(R/dr))-1
        # sine DVR on (0,R)
        ii=np.arange(1,N+1); a,b=np.meshgrid(ii,ii,indexing='ij')
        with np.errstate(divide='ignore',invalid='ignore'):
            T=(np.pi**2/(4*R*R))*((-1.)**(a-b))*(1/np.sin(np.pi*(a-b)/(2*(N+1)))**2-1/np.sin(np.pi*(a+b)/(2*(N+1)))**2)
        T[ii-1,ii-1]=(np.pi**2/(4*R*R))*((2*(N+1)**2+1)/3-1/np.sin(np.pi*ii/(N+1))**2)
        H=np.zeros((N*nch,N*nch),complex)
        for i in range(N):
            for q in range(i,N):
                O=F[i].conj().T@MF[q]; H[i*nch:(i+1)*nch,q*nch:(q+1)*nch]=T[i,q]*O
            H[i*nch:(i+1)*nch,i*nch:(i+1)*nch]+=np.diag(E[i]+28/r[i]**2)
        H=np.triu(H); H=H+H.conj().T-np.diag(np.diag(H).real)
        w,v=sl.eigh(H,subset_by_index=[0,4]); 
        dens=(abs(v[:,0])**2).reshape(N,nch).sum(1); rm=(dens*r[:N]).sum()
        print("R=%.1f"%R,"E:",np.round(w,5)," E*2R^2/7.588^2:",np.round(w*2*R*R/7.5883**2,3)," <r> of lowest: %.2f"%rm,"t=%.0f"%(time.time()-t0),flush=True)
