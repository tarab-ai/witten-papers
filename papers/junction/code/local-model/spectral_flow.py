# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""Eigenvalues (rates) of the frozen operator along a path of equivariant immersed tori from the link of the cone to the link of the outer end
y = n + eps psi.  Net number of eigenvalues that move from the right of the line to the left = index of the linearised problem."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
from ends import *
K=int(sys.argv[1]); bs=Basis(K,3*int(np.ceil(K*1.2*2.5/3)))
yc=bs.fit(cone(bs.pa,bs.pb))[0]; ym=bs.fit(np.eye(7)[6]*mfun(bs.pa,bs.pb)[:,None])[0]
z,h=cover(bs.pa,bs.pb,1,0); n=bs.fit(from_zvwh(z,0*z,0*z,h))[0]
U,A1,A0=psi_mode(bs,n); lam,x,sv=ls_rate(A1,A0,.57); ps=U@x
# split of the cone: z part and (v,w) part ; sign of psi fixed by the cone at the core
zc,vc,wc,_=zvwh(cone(bs.pa,bs.pb)); yz=bs.fit(from_zvwh(zc,0*zc,0*zc,0*bs.pa))[0]; yu=yc-yz
ps/=np.sqrt(((bs.B0@ps)**2).sum(1)@bs.wq); e=1e-7
def core(y):                                             # derivative of (v, conj w) along a at theta = 0
    B=bs.evalmat(np.array([0.]),np.array([0.])); z,v,w,h=zvwh(B[1]@y); return v[0],np.conj(w[0]),z[0],h[0]
print("core slopes (v, conj w, z, h): cone",np.round(core(yc),4)," psi",np.round(core(ps),4))
r=(np.conj(core(yc)[0])*core(ps)[0]+np.conj(core(yc)[1])*core(ps)[1]).real; ps*=np.sign(r)
print("lam =",lam," sign chosen:",np.sign(r)," core slopes psi",np.round(core(ps)[:2],4)," ratio v/conj w: cone",core(yc)[0]/core(yc)[1]," psi",core(ps)[0]/core(ps)[1])
if __name__=="__main__":
    def show(tag,y):
        A,BN,g=rate_operator(bs,y); ev,_=rates(A); near=ev[(ev.real>-5.2)&(ev.real<4.6)]
        X=bs.B0@y; ph=phi3(X,bs.Ba@y,bs.Bb@y); ar=np.sqrt(ph**2+(E3(X,bs.Ba@y,bs.Bb@y)**2).sum(1))
        print(f"{tag}: normal {BN.shape[1]:4d} gap {g[g<.5].max():.2f} {g[g>=.5].min():.2f} max angle |chi|/area {np.sqrt(1-(ph/ar)**2).max():.2f} max phi/area {(ph/ar).max():+.2f} n(<-.5)={int((ev.real<-.5).sum())} n(>-.5)={int((ev.real>-.5).sum())} ",np.array2string(np.round(near,2),max_line_width=250))
    for s in np.linspace(0,1,11):                        # first open h, then turn z, then shrink u
        show(f"h={s:.1f}",yc+s*.35*ym)
    for s in np.linspace(0,1,11)[1:]:
        show(f"z->n {s:.1f}",(1-s)*(yz+.35*ym)+s*n+yu*(1-s)+s*.8*ps)
    for e in (.6,.45,.34,.25,.19,.14,.1,.07,.05): show(f"eps={e:.2f}",n+e*ps)
