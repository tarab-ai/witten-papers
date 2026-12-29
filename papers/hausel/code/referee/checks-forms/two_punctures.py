# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). Nothing to do with cryptography, code-breaking or security.
# Referee check of genus2.md 5.2: is the constant c(W_a(rho)) <= C rho uniform in a? Test for the fibre-constant forms with values in
# Gamma_0 (the only block with monodromy) on {|u|_max < U} minus the two discriminant points u = 0, a^2/4, for the family
# y^2 = x(x^2+ax+u), semi-flat metric: base Im(conj(w1) w2)|du|^2, fibre of area 1, |v|^2 = |v1 w2 - v2 w1|^2/Im(conj(w1) w2), w_i = periods of dx/y.
# rho = (size of the set) ~ U^{3/4}, sigma = |a|^{3/2}. Tensor grid refined near the two points, transition matrices in SL(2,Z) from continuity of periods.
# H^0 = 0, H^2 = 0, H^1 = 2-dimensional (punctures left open), so both least singular values below are over all of (ker)^perp.
import os
os.environ.setdefault('OMP_NUM_THREADS','2'); os.environ.setdefault('VECLIB_MAXIMUM_THREADS','2')
import warnings; warnings.filterwarnings('ignore')
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
def agm(a,b):
    a=np.array(a,complex); b=np.array(b,complex)
    for _ in range(9):
        c=(a+b)/2; d=np.sqrt(a*b); f=np.abs(c-d)>np.abs(c+d); d=np.where(f,-d,d); a,b=c,d
    return a
def periods(a,u):
    s=np.sqrt(a*a-4*u+0j); e1=0*u; e2=(-a+s)/2; e3=(-a-s)/2
    A=np.sqrt(e1-e3); w1=np.pi/agm(A,np.sqrt(e1-e2)); w2=1j*np.pi/agm(A,np.sqrt(e2-e3))
    f=(np.conj(w1)*w2).imag<0; return w1,np.where(f,-w2,w2)
def grid(lo,hi,p,L,n):   # nodes in [-L,L], refined near the points p, none of them a node: density 1/(dist+s)
    x=np.linspace(-L,L,200001); dens=sum(1/(np.abs(x-q)+0.02*max(hi-lo,1e-9)) for q in p)+1/L
    c=np.concatenate([[0],np.cumsum((dens[1:]+dens[:-1])/2)]); c/=c[-1]; g=np.interp(np.linspace(0,1,n),c,x)
    for q in p:
        i=np.searchsorted(g,q); m=(g[i-1]+g[i])/2; g[i-1]+=(q-m)*.999; g[i]+=(q-m)*.999   # q in the middle of a cell
    assert (np.diff(g)>0).all(); return g
def run(ratio,n):
    U=1.; a=2*np.sqrt(ratio*U)                       # second point at a^2/4 = ratio*U
    q=a*a/4
    X=grid(0,q,[0.,q],U,n); Y=grid(0,q,[0.],U,n-(n%2)*0+1-(n%2))
    nx,ny=len(X),len(Y); XX,YY=np.meshgrid(X,Y,indexing='ij'); u=XX+1j*YY
    w1,w2=periods(a,u)
    dual=lambda g: np.concatenate([[ (g[1]-g[0])/2 ],(g[2:]-g[:-2])/2,[(g[-1]-g[-2])/2]])
    dx,dy=np.diff(X),np.diff(Y); Dx,Dy=dual(X),dual(Y)
    def Q(w1,w2):
        I=(np.conj(w1)*w2).imag; return np.array([[abs(w2)**2,-(w2*np.conj(w1)).real],[-(w2*np.conj(w1)).real,abs(w1)**2]])/I
    def trans(p,r):   # frame at r in terms of frame at p: periods(r) ~ M periods(p), M integral, via the intermediate points if needed
        K=4
        while True:
            z=[u[p]+(u[r]-u[p])*k/K for k in range(K+1)]; W=[periods(a,np.array(t)) for t in z]; T=np.eye(2); ok=True
            for A,B in zip(W,W[1:]):
                bA=np.array([[A[0].real,A[0].imag],[A[1].real,A[1].imag]]); bB=np.array([[B[0].real,B[0].imag],[B[1].real,B[1].imag]])
                m=bB@np.linalg.inv(bA); R=np.round(m)
                if abs(m-R).max()>.08 or abs(np.linalg.det(R)-1)>.1: ok=False; break
                T=R@T
            if ok: return T
            K*=2
            assert K<5000
    idx=lambda i,j: i*ny+j
    N=nx*ny; M0=[];
    for i in range(nx):
        for j in range(ny):
            I=(np.conj(w1[i,j])*w2[i,j]).imag; M0.append(Q(w1[i,j],w2[i,j])*I*Dx[i]*Dy[j])
    # sections v = (v1,v2) = periods of a closed fibre 1-form on the frame; v at r in the frame of p: v_r = T v_p for a flat section
    edges=[];Tm=[];M1i=[];eid={}
    for i in range(nx):
        for j in range(ny):
            for di,dj in ((1,0),(0,1)):
                if i+di<nx and j+dj<ny:
                    T=trans((i,j),(i+di,j+dj)); eid[(i,j,di)]=len(edges); edges.append((idx(i,j),idx(i+di,j+dj))); Tm.append(T)
                    m=(u[i,j]+u[i+di,j+dj])/2; W1,W2=periods(a,np.array(m)); W=np.array([W1,W2])
                    # frame at the first node transported to the midpoint: match lattice
                    b0=np.array([w1[i,j],w2[i,j]]); K=1
                    B=np.array([[W1.real,W1.imag],[W2.real,W2.imag]]); cur=np.array([[b0[0].real,b0[0].imag],[b0[1].real,b0[1].imag]]); 
                    # subdivide for safety
                    st=16; R=np.eye(2); prev=cur
                    for k in range(1,st+1):
                        z=periods(a,np.array(u[i,j]+(m-u[i,j])*k/st)); nb=np.array([[z[0].real,z[0].imag],[z[1].real,z[1].imag]])
                        c=np.round(nb@np.linalg.inv(prev)); R=c@R; prev=nb
                    F=np.linalg.inv(R)@prev; f1=F[0,0]+1j*F[0,1]; f2=F[1,0]+1j*F[1,1]
                    h=(Dy[j]/dx[i]) if di else (Dx[i]/dy[j]); M1i.append(np.linalg.inv(Q(f1,f2)*h))
    E=len(edges); r,c,v=[],[],[]
    for k,(p,q2) in enumerate(edges):
        Ti=np.linalg.inv(Tm[k])
        for s in range(2):
            r.append(2*k+s);c.append(2*p+s);v.append(-1.)
            for t in range(2):
                if abs(Ti[s,t])>1e-9: r.append(2*k+s);c.append(2*q2+t);v.append(Ti[s,t])
    D0=sp.csr_matrix((v,(r,c)),shape=(2*E,2*N))
    r,c,v=[],[],[];M2i=[];f=0;hol=0
    for i in range(nx-1):
        for j in range(ny-1):
            e1=eid[(i,j,1)];e2=eid[(i+1,j,0)];e3=eid[(i,j+1,1)];e4=eid[(i,j,0)]
            H=np.linalg.inv(Tm[e4])@np.linalg.inv(Tm[e3])@Tm[e2]@Tm[e1]
            if abs(H-np.eye(2)).max()>1e-6: hol+=1; continue            # the two cells containing the punctures
            for s in range(2):
                r+= [2*f+s,2*f+s];c+=[2*e1+s,2*e4+s];v+=[1.,-1.]
                A=np.linalg.inv(Tm[e1]);B=np.linalg.inv(Tm[e4])
                for t in range(2):
                    if abs(A[s,t])>1e-9: r.append(2*f+s);c.append(2*e2+t);v.append(A[s,t])
                    if abs(B[s,t])>1e-9: r.append(2*f+s);c.append(2*e3+t);v.append(-B[s,t])
            m=(u[i,j]+u[i+1,j+1])/2
            st=16; R=np.eye(2); prev=np.array([[w1[i,j].real,w1[i,j].imag],[w2[i,j].real,w2[i,j].imag]])
            for k in range(1,st+1):
                z=periods(a,np.array(u[i,j]+(m-u[i,j])*k/st)); nb=np.array([[z[0].real,z[0].imag],[z[1].real,z[1].imag]])
                c0=np.round(nb@np.linalg.inv(prev)); R=c0@R; prev=nb
            F=np.linalg.inv(R)@prev; f1=F[0,0]+1j*F[0,1]; f2=F[1,0]+1j*F[1,1]; I=(np.conj(f1)*f2).imag
            M2i.append(Q(f1,f2)/(I*dx[i]*dy[j])); f+=1
    D1=sp.csr_matrix((v,(r,c)),shape=(2*f,2*E)); assert abs(D1@D0).max()<1e-6; assert hol==2,hol
    bd=lambda L: sp.block_diag(L,format='csr')
    M0b,M1inv,M2b=bd(M0),bd(M1i),bd(M2i); M1b=bd([np.linalg.inv(x) for x in M1i])
    K0=(D0.T@M1b@D0).tocsc(); l0=sl.eigsh(K0,k=1,M=M0b.tocsc(),sigma=-1e-9,which='LM')[0][0]
    M2inv=bd([np.linalg.inv(x) for x in M2i]).tocsc(); K1=(D1@M1inv@D1.T).tocsc()     # (M2^-1) lambda: D1 M1^-1 D1^T y = lambda M2^-1 y
    l1=sl.eigsh(K1,k=1,M=M2inv,sigma=-1e-9,which='LM')[0][0]
    # size of the set: distance from u = q to the boundary ~ int |du| sqrt(I); use the g_B-area
    area=sum(m[0,0]*0+ (np.conj(w1[i,j])*w2[i,j]).imag*Dx[i]*Dy[j] for (i,j),m in zip(((i,j) for i in range(nx) for j in range(ny)),M0))
    return area**.5,l0**-.5,l1**-.5
if __name__=='__main__':
    print("ratio (sigma/rho)^{4/3}/4 ; n ; rho := sqrt(area) ; c/rho in degree 0->1 ; c/rho in degree 1->2 (coefficients in Gamma_0)")
    for ratio in (.5,.2,.05,.01,1e-3,1e-4):
        for n in ((20,30) if ratio>.1 else (30,)):
            rho,c0,c1=run(ratio,n); print(f"{ratio:8.0e} {n:4d} {rho:8.4f} {c0/rho:8.4f} {c1/rho:8.4f}",flush=True)
