# Context (true and complete): mathematics, calibrated geometry (Cayley four-folds in flat eight-space, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS (interval arithmetic, mpmath.iv).  Values of (z,h) and of the profile psi = (v, wbar) of N at infinity at the points of the torus E over
the poles of the sphere (z = 0, h = +-1): the points theta = (2 pi/3)(j,j').  Input: existence/data/outer_hp.npz, centres c_k and radii r with
   sum_k |f_k - c_k| e^{|k|/10} <= r   (existence/outer_hp.py, reread there), so |f(theta) - sum c_k e^{ik.theta}| <= r at every point."""
import numpy as np, hashlib
from mpmath import iv, mp
iv.prec=140; mp.dps=30
P=str(__import__('pathlib').Path(__file__).resolve().parent / '../existence/data/outer_hp.npz')
print('sha1 of the data file:',hashlib.sha1(open(P,'rb').read()).hexdigest())
o=np.load(P); M=int(o['M']); print('lam =',float(o['lam']),'+-',float(o['rlam']),' radii z,h,vb:',float(o['rz']),float(o['rh']),float(o['rvb']))
c3=[iv.mpf(1),-iv.mpf(1)/2,-iv.mpf(1)/2]; s3=[iv.mpf(0),iv.sqrt(3)/2,-iv.sqrt(3)/2]      # e^{2 pi i q/3}
def value(c,r,j,k):
    """sum c_{mn} e^{i(m a+n b)} at a = 2 pi j/3, b = 2 pi k/3: first exact sums over the three classes of (m j+n k) mod 3"""
    re=[iv.mpf(0)]*3; im=[iv.mpf(0)]*3; n=np.arange(-M,M+1)
    for x,y in zip(*np.nonzero(c)):
        q=int(n[x]*j+n[y]*k)%3; z=complex(c[x,y]); re[q]+=iv.mpf(z.real); im[q]+=iv.mpf(z.imag)
    R=sum((re[q]*c3[q]-im[q]*s3[q] for q in range(3)),iv.mpf(0)); I=sum((re[q]*s3[q]+im[q]*c3[q] for q in range(3)),iv.mpf(0))
    e=iv.mpf([-r,r]); return R+e,I+e
sh=lambda t:'%+.15f(%.0e)'%(float(mp.mpf(t.mid)),float(mp.mpf(t.delta)))
for j in range(3):
    for k in range(3):
        z=value(o['z'],float(o['rz']),j,k); h=value(o['h'],float(o['rh']),j,k); v=value(o['vb'],float(o['rvb']),j,k); w=value(o['vb'],float(o['rvb']),-j,-k)
        # w-bar(theta) = v-bar(-theta) up to conjugation: see base_fields in existence/series.py (ww = v at -theta)
        if abs(float(mp.mpf(h[0].mid)))<.5: print((j,k),'over the equator: h =',sh(h[0]),' |z|^2 =',sh(z[0]**2+z[1]**2)); continue
        a=iv.sqrt(v[0]**2+v[1]**2) if not (0 in v[0] and 0 in v[1]) else v[0]**2+v[1]**2
        b=iv.sqrt(w[0]**2+w[1]**2) if not (0 in w[0] and 0 in w[1]) else w[0]**2+w[1]**2
        print((j,k),'h =',sh(h[0]),' z =',sh(z[0]),sh(z[1]),'\n      vb(theta)  =',sh(v[0]),sh(v[1]),'\n      vb(-theta) =',sh(w[0]),sh(w[1]),'  nonzero:',(not(0 in v[0] and 0 in v[1]),not(0 in w[0] and 0 in w[1])))
