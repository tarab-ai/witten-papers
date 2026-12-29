# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""CHECK of joints.py: (1) the defects at ten joints against exact fractions (random coefficients); every error must be below the bound of the function dot;
P_k + H_k has the same value and slope on both sides of the joint (exact fractions, the same coefficients);
(2) the cubic Hermite basis has the end values and slopes used.   usage: python joints_check.py"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from joints import *
z=np.load(SCR+'fhat.npz'); c,ed=z['c'],z['ed']; rng=np.random.default_rng(1); tot=nz=0; worst=0.; F=lambda x:Fr(float(x))
def jump(A,B,ha,hb): return dot([((float((-1)**p),0.),RI(B[p])) for p in range(13)]+[((-1.,0.),RI(A[p])) for p in range(13)]),dot([(dd(Fr(2*p)*(-1)**(p-1)/hb),RI(B[p])) for p in range(1,13)]+[(dd(-Fr(2*p)/ha),RI(A[p])) for p in range(1,13)])
for k in (1,5,6,33,34,60,61,75,88,90):
    A,B=np.array(c[k-1]),np.array(c[k]); ha,hb=F(ed[k])-F(ed[k-1]),F(ed[k+1])-F(ed[k]); v,w=jump(A,B,ha,hb); m=0.
    for _ in range(300):
        i=(int(rng.integers(2)),int(rng.integers(7)),int(rng.integers(40,73)),int(rng.integers(40,73)))
        pa,pb=[[F((C[p,i[1],i[2],i[3]].real if i[0]==0 else C[p,i[1],i[2],i[3]].imag)) for p in range(13)] for C in (A,B)]
        x=sum(pb[p]*(-1)**p-pa[p] for p in range(13)); y=sum(Fr(2*p)*(pb[p]*(-1)**(p-1)/hb-pa[p]/ha) for p in range(1,13))
        for q,(val,er) in ((x,v),(y,w)): d=abs(F(val[i])-q); assert d<=F(er[i]); m=max(m,float(d)/er[i]); tot+=1; nz+=q!=0
        # value and slope of P + H at the joint from both sides: H(right end of k-1) = x/2, H(left end of k) = -x/2, the same for the slopes
        assert sum(pa)+x/2==sum(pb[p]*(-1)**p for p in range(13))-x/2 and sum(Fr(2*p)*pa[p] for p in range(1,13))/ha+y/2==sum(Fr(2*p)*pb[p]*(-1)**(p-1) for p in range(1,13))/hb-y/2
    worst=max(worst,m); print('joint %2d t %.4f: 600 comparisons, largest error/bound %.1e'%(k,ed[k],m),flush=True)
# (2) the Hermite basis: end values and slopes, exact
h=Fr(1,18); B=[[1,0,-3,2],[0,0,3,-2],[0,h,-2*h,h],[0,0,-h,h]]; val=lambda b,x:sum(b[j]*x**j for j in range(4)); sl=lambda b,x:sum(j*b[j]*x**(j-1) for j in range(1,4))/h
print('Hermite basis (value left, right, slope left, right):',[[int(val(b,Fr(0))),int(val(b,Fr(1))),int(b[1]/h),int(sl(b,Fr(1)))] for b in B])
print('%d comparisons, %d defects different from 0, largest error/bound %.1e'%(tot,nz,worst))
