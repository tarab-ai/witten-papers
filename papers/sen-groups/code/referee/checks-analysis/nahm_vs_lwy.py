# Context (true and complete): pure mathematics, hyperkaehler geometry: moduli spaces of magnetic monopoles on R^3 and their
# square-integrable harmonic forms (generalisations of Sen's conjecture, hep-th/9402032).  Nothing here concerns cryptography,
# code-breaking or security.
#
# Other end of the same exact SU(3) space m=2a1^+a2^ (nahm_su3_21.py): the chart pi=(a1^+a2^, a1^).  The two a1-monopoles are far apart (D),
# the a2-monopole is near ONE of them, down to distance 6e-5 (smallest row kept) from the point where the cluster has a circle of T as stabiliser (centre of Taub-NUT).
# (1) exact Gram matrix of (rotations, K_xi) against the Lee-Weinberg-Yi metric (justifies its use in lwy_scales.py);
# (2) exact against the PRODUCT metric of Theorem 4.1 for this chart, with the twist by Q_1, Q_2:  D*max|ratio-1| must be bounded.
# Range: k'>=1e-4 (beyond that the ODE loses e^D in double precision: a run at k'=1e-5 gave no usable numbers).  On the axis (angle 0) the
# a2-monopole is at distance D e^{-12} from the a1-monopole; the fixed point itself is approached, not reached.  Rows with distance < e^{-D} are
# left out (two rows at k'=1e-2): the positions of the a1-monopoles are read off from the bulk of the Nahm data, which gives them only up to e^{-D}.
# The orientation SG of the phases (one global sign for all clusters) is not computed; the better of the two values is printed.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from nahm_su3_21 import full
from scipy.special import ellipk
C=np.array([[2,2,-1],[2,2,-1],[-1,-1,2.]])                      # particles: a1,a1,a2 ; (a^,b^)
def gram(x,w,C,U):                                               # Gram of rotations (3) and K_(1,0),K_(0,1), units 2 pi ; U: extra vertical part of rotations
    k=len(x); M=np.diag(w).astype(float); V=np.zeros((k,5))
    for a in range(k):
        for b in range(k):
            if a!=b:
                r=x[a]-x[b]; d=np.linalg.norm(r); M[a,a]-=C[a,b]/(2*d); M[a,b]=C[a,b]/(2*d); V[a,:3]+=SG*.5*C[a,b]*r/d
        V[a,:3]+=U[a]; V[a,3+TY[a]]=1.                           # nu a(xi)
    X=np.array([[np.cross(np.eye(3)[i],x[a]) for i in range(3)]+[np.zeros(3)]*2 for a in range(k)])
    return np.einsum('ab,aim,bjm->ij',M,X,X)+V.T@np.linalg.solve(M,V)
def ratios(P,Q): L=np.linalg.cholesky(Q); return np.linalg.eigvalsh(np.linalg.solve(L,np.linalg.solve(L,P).T))
rng=np.random.default_rng(4); q,_=np.linalg.qr(rng.normal(size=(3,3))); R=q*np.sign(np.linalg.det(q))
if __name__=='__main__':
    a,b=1.,.8
    for kp in (1e-2,1e-3,1e-4):                                  # k' ; D between K and 2K
        k=np.sqrt(1-kp*kp); K=ellipk(k*k)
        for Dt,th in ((6.,.6),(6.,.3),(6.,.1),(6.,.02),(6.,0.)):          # D*(distance of the pole from the junction), angle of n to the axis
            D=(2*K-Dt)/a; n=np.array([np.sin(th)*.6,np.sin(th)*.8,np.cos(th)])
            c,x,S,H,P,rot=full(a,b,k,D,R,n); y=[c+.5*D*R[:,2],c-.5*D*R[:,2]]
            if np.linalg.norm(x-y[1])<np.linalg.norm(x-y[0]): y=y[::-1]
            null=np.array([0,0,0,1.,-1.]); kn=null@P@null
            dist=np.linalg.norm(x-y[0])
            if dist<np.exp(-D*a): continue
            pos=[y[0],y[1],x]; w=[a,a,b]; best=[];
            for SG in (1,-1):
                TY=[0,0,1]; r=np.abs(ratios(P,gram(pos,w,C,np.zeros((3,3))))-1).max()
                p1=(a*y[0]+b*x)/(a+b); p2=y[1]; dd=np.linalg.norm(p1-p2); nn=(p1-p2)/dd
                q0=[y[0]-p1,x-p1]
                TY=[0,1]; m2=np.array([2.,-1.])                  # (a^,m_2) for a=a1,a2
                Q=gram(q0,[a,b],np.array([[2,-1],[-1,2.]]),[SG*.5*m2[0]*nn,SG*.5*m2[1]*nn])
                TY=[0]; Q+=gram([0*nn],[a],np.array([[2.]]),[-SG*.5*nn])      # (a1^,a1^+a2^)=1
                Q[:3,:3]+=(a+b)*(p1@p1*np.eye(3)-np.outer(p1,p1))+a*(p2@p2*np.eye(3)-np.outer(p2,p2))
                best.append((np.abs(ratios(P,Q)-1).max(),r,dd))
            best.sort(); print("k'=%.0e D=%6.2f e^-D=%.0e distance(a2,a1)=%.2e |K_xi0|^2/2pi=%.1e | LWY: max|ratio-1|=%.1e | product of 4.1: max|ratio-1|=%.4f, times d: %.3f"%(kp,D,np.exp(-D*a),dist,kn,best[0][1],best[0][0],best[0][0]*best[0][2]),flush=True)
