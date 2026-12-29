# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS: transversality of the frame nu(w) for t >= 6, all slopes 0 < eps <= e0: c_T <= 1.25 in Lemma 5.7 of note-junction/junction.tex (the hand argument is there).
Only l^1 norms of the stored Fourier coefficients of f_2..f_15 are used (averaging over G does not increase them), and from outer_nk.out:
m >= .345 r^2 and b >= 2.318 at distance r <= 1.2 from the cores, m >= .530 beyond;  sup |psi| from the enclosures of outer_hp.py.   The factor 1 + 1e-9 covers rounding."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
SCR=os.environ['JSCR']; UP=1+1e-9; LAM=.56970062422; l=1-.56970062420; e0=.030955; f=np.load(SCR+'fhat.npz')['f']; M=f.shape[-1]//2; r=np.arange(-M,M+1); a,b=np.meshgrid(r,r,indexing='ij'); K=np.sqrt(a*a-a*b+b*b); s=np.sqrt((abs(f)**2).sum(1))
n=[[float((s[j]*K**p).sum()*UP) for p in range(3)] for j in range(16)]
# sup |psi| <= maximum over a grid of spacing 2 pi/L + covering radius * l1(|k| psi)
L=1200; E=np.exp(2j*np.pi*(np.outer(np.arange(L),r)%L)/L); v=np.sqrt(sum((abs((E@f[1,i]@E.T).real)**2) for i in range(7))).max(); sp=(v+2*np.pi/L*.66667*n[1][1])*UP
hor,ver=range(2,16,2),range(3,16,2); S=lambda J,p,q,w=lambda j:1.: sum(w(j)*e0**(j-q)*n[j][p] for j in J)*UP
D1h,D2h,D1v=S(hor,1,2),S(hor,2,2),S(ver,1,3); print('sup |psi| <= %.4f ; g_h = sum eps^(j-2) f_j (j even), g_v = sum eps^(j-3) f_j (j odd):  |d g_h| <= %.3f  |dd g_h| <= %.3f  |d g_v| <= %.3f'%(sp,D1h,D2h,D1v))
A,B=.345,np.sqrt(2.318); t0=LAM*e0*sp/2*UP
# r <= 1.2: |d g_h| <= D2h r (d g_h = 0 at the cores), (m^2+eps^2 b)^(1/2) >= (A^2 r^4 + eps^2 B^2)^(1/2) ; max of r/(..) = (2 A B eps)^(-1/2)
h_=max(e0**1.5*D2h/np.sqrt(2*A*B),e0**2*D1h/.530); v_=max(e0**2*D1v/B,e0**3*D1v/.530); t1=np.hypot(h_,v_)*UP; w=lambda j:abs(1-j*l); t2=np.hypot(e0**2*S(hor,0,2,w),e0**3*S(ver,0,3,w))*UP
c=(1+t0+t1)/(np.sqrt(1-t0*t0)-np.hypot(t0+t1,2*t0+t2))*UP; print('tau_0 <= %.5f  tau_1 <= %.5f  tau_2 <= %.5f   (all increase with eps)   c_T <= %.4f'%(t0,t1,t2,c)); assert c<1.25
