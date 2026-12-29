# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""4.2 (c) of proof4.md: bound of (L_N - L_{F^}) e in the norm Y by q |e|_X, N = F^ + v, |Theta v|_X <= R = 5.5e-9, e not smoothed.
The products (proof3.md, Section 5), v_i, e_i the components, z_v, z_e the t-parts; all arguments of psi are decomposable, |psi(a,b,c,.)| <= |a||b||c| :
   Y-terms   Y ^ (v_1 ^ e_2 + e_1 ^ v_2)           <= phi om|Y| (|v_1|^2+|v_2|^2)^(1/2) (|e_1|^2+|e_2|^2)^(1/2)
   z-terms   z_v ^ (y_1 ^ e_2 + e_1 ^ y_2)          <= phi om|(y_1,y_2)| |z_v| |e| ,   z_e ^ (y_1 ^ v_2 + v_1 ^ y_2)  <= phi om|(y_1,y_2)| |z_e| |v|
 v: sup in t and x (factors s, K_x);  e: L^2 in t and x.  A, I_C / min w: envelopes of the norm X as in nk.py; |z_v| carries 1 + zeta.
 The maxima over the cells (t <= 6) and the outer end t = 6 are taken from the certified constants of existence/ ; the arithmetic of this file is floating point."""
import os,sys; EX=str(__import__('pathlib').Path(__file__).resolve().parent / '../existence'); os.environ['JSCR']=EX+'data/'; sys.path.insert(0,EX); sys.dont_write_bytecode=True
import numpy as np, nk
D=dict(np.load(EX+'data/const_mid_0_400.npz')); O={k:tuple(v) for k,v in np.load(EX+'data/outer_nk.npz').items()}; P=(.00219,-2.41,.275,.00232,1.923); R=5.5e-9
_,r=nk.combine(D,O,P); A,IC,phi=r['A'],r['IC'],r['phi']; t1=np.r_[D['t1'],6.]; tl=nk.tau_of(t1,P); Kx=1.0997/tl+1.4; al=P[4]; tt=P[3]
app=lambda k:np.r_[D[k],O[k][0]]*(1+1e-6); p1,p2=app('p1'),app('p2')
wmin=np.r_[D['wmin'],(O['wmin'][0] if 'wmin' in O else D['wmin'][-1])]*(1-1e-6); aw=al+max(D['lt'].max(),O['lt'][0]); eb=max((1-2*al*tt)**-.5,(1-2*aw*tt)**-.5); s=np.sqrt(1/(2*tt)+2*aw*eb**2)
Y=(phi*p1*Kx*A*A).max()*s; Zt=(phi*p2*Kx*A*IC/wmin).max()*s; zeta=.01
q=(Y+Zt*(1+zeta)+Zt)*R; cub=3*r['C']*R*R
g=-1.15+.275+max(O['p1'][1],O['p2'][1]); print('growth rate for t > 6 of phi K_x p_i (A, I_C, w do not grow: %s): %.3f'%([O[k][1] for k in ('ia','ic','wmin')],g)); assert g<0
print('Y-terms %.3e, z-terms %.3e (each); q = %.4f ; cubic term <= %.4f ; delta_0 = %.4f ; sum = %.4f ; version 1: 2BR = %.3f'%(Y,Zt,q,cub,r['d0'],r['d0']+q+cub,2*r['B']*R))
