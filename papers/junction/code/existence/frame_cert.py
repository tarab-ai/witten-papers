# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS: the 7 x 7 matrix (F_t, F_a, F_b, N) is invertible for all t <= 6 and all theta: F is an immersion and N is a frame of a complement of its tangent spaces.
Explicit approximate inverse Y (trigonometric polynomial); |1 - B Y| <= q < 1 in the l^1 norm of the coefficients, on every element (one cell; the cone end is one cell).
usage: python frame_cert.py"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mid_cert import *
def seven(y,yt,n,X,KS):
    dd=lambda m,al:(lambda e:Mat(X,e.c,e.rho+m.rho*KS*1.16))(Mat(X,m.c,0.).d(al)); c=[y+yt,dd(y,0),dd(y,1),n]; return Mat(X,np.concatenate([m.c for m in c],1),np.concatenate([m.rho for m in c],1))
if __name__=='__main__':
    D=load('mid_final.npz'); E=load('mid_final2.npz'); worst=0; Mat.strict=False
    for k in range(-1,72):
        if k!=-1 and k<KC: continue
        X=Ctx(44 if k<32 else 64 if k<52 else 84 if k<62 else 104,3); Q,i=(D,k) if k<66 else (E,k-66)
        if k==-1: (y,yt),(n,_)=cone_tm(D.Fc,X),cone_tm(D.Nc,X)
        else: (y,yt),(n,_)=Q.tm(Q.F[3*i:3*i+4],i,.5,.5,X),Q.tm(Q.N[3*i:3*i+4],i,.5,.5,X)
        B=seven(y,yt,n,X,D.KS); Y,q=B.inv(); worst=max(worst,q); print('element %d  t <= %.4f  M %d  q = %.1e'%(k,D.ed[k+1] if k>=0 else D.ed[KC],X.M,q),flush=True)
    print('largest q %.2e : %s'%(worst,'F is an immersion, N is transversal, for all t <= 6' if worst<1 else 'NOT certified'))
