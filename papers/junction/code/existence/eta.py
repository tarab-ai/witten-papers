# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""The size eta of the residual of F^ in the norm of proof3.md, Section 6:  eta^2 = int dt  sup_x om^2 || Theta(R/phi) ||^2 , Theta = (1 + tau_t d_t)(1 - tau^2 Lap), mean over T^2,
   |Theta(R/phi)| <= [ (1 + tau^2 D^2)(|R| + tau_t(|1 - gam| |R| + |R_t|)) + 2 mu tau_t tau^2 D^2 |R| ]/phi  in L^2(T^2) for spectra in |k| <= D.
y^ is the stored function plus the corrections of joints.py, which make it exactly C^1 in t:  R(y + H) = R(y) + L[H] + O(H^2),  L[H] = psi(Z,y_1,y_2,.) + psi(Y,H_1,y_2,.) + psi(Y,y_1,H_2,.), Z = H + H_t,
   and Theta(L[H]/phi) is bounded with the om-weighted sups of const_mid.py and the L^2 norms of H (function corr; the product rule for 1 - tau^2 Lap as in Section 5).
(1) t <= t0 : F^ = e^t(C + s D), s = e^{t-t0}: R = s R1 + s^2 R2 + s^3 R3 (C exactly associative);   (2) elements of resid_mid.py;
(3) t >= TS : R = sum_{j>=3} eps^j K_j (K_0 = K_1 = K_2 = 0 exactly), plus the terms with q for t < TQ and the switched-off difference E at TS; for t >= 6 the term j = 3 needs K_3 = 0 at the cores (Lemma 1.1).
usage: python eta.py const.npz outer_nk.npz resid.npz  tau_c t_b mu0 tau_t alpha"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from nk import *
from series import Kseries,mu
from joints import hermite,TC
U=2.**-53
def corr(o,H,Z,Zt,S,P,g,t,phi):
    """bound of om |Theta((R(y+H)-R(y))/phi)| in L^2(T^2) on one cell: o = constants of the cell, H[j] = norms of d_t^j H, Z, Zt = norms of H + H_t and its t-derivative (index 0,1,2: L^2 with |k|^p (1+TC^2|k|^2); 3,4: l^1 with |k|^{p-3}), S = l^1 norms of Y, dy, Y_t, dy_t"""
    tt=P[3]; T2=tau_of(t,P)**2; assert T2<=TC*TC; w3,w4,w6,w8,w4t=[o[k]*o['wmax'] for k in ('q3','q4','q6','q8','q4t')]; pY=o['p2']*S[0]
    a0=o['q9']*Z[0]+T2*(2*w3*Z[1]+w4*Z[0])+pY*H[0][1]+T2*(2*o['q1']*H[0][2]+o['q2']*H[0][1])                                                # om |(1 - tau^2 Lap) L[H]| ; tau^2 om|Lap L| <= a0 + om|L| <= 2 a0
    a1=o['q9']*Zt[0]+T2*(2*w3*Zt[1]+w4*Zt[0])+w6*Z[0]+T2*(2*w8*Z[1]+w4t*Z[0])+pY*H[1][1]+T2*(2*o['q1']*H[1][2]+o['q2']*H[1][1])+o['q5']*H[0][1]+T2*(2*o['q7']*H[0][2]+o['q2t']*H[0][1])
    E=sum(H[j][3]+H[j][4] for j in range(3)); assert E<1e-9; quad=200*sum(S)*E*E*o['om']*(1+T2*3*(1.1548*84)**2*3); return (a0*(1+tt*(g+4*P[2]))+tt*a1+quad)/phi*UP
def l1(c,p=0):
    m=(c.shape[-1]-1)//2; r=np.arange(-m,m+1); k=np.sqrt(r[:,None]**2-r[:,None]*r[None]+r[None]**2.); return float((np.sqrt((abs(c)**2).sum(0))*k**p).sum())*UP
class Gr:                                                     # values and conformal derivatives on the L x L grid
    def __init__(s,L): s.L=L
    def __call__(s,c,der=(0,1,2)):
        m=(c.shape[-1]-1)//2; r=np.arange(-m,m+1); E=np.exp(2j*np.pi*(np.outer(np.arange(s.L),r)%s.L)/s.L); f=[1.,1j*(r[:,None]-r[None]/2),1j*np.sqrt(.75)*np.broadcast_to(r[None],(2*m+1,)*2)]; o=[((E@(c*f[k])@E.T).real).reshape(c.shape[0],-1) for k in der]; return o if len(o)>1 else o[0]
def main(D,O,rs,P):
    tc,tb,mu0,tt,al=P; ph=lambda t:PHI(t)*(1-1e-4); lo=lambda a,b:np.minimum(ph(a),ph(b)); q=np.load(SCR+'fhat.npz'); c,ed,cone,f=q['c'],q['ed'],q['cone'],q['f']; TS=ed[-1]; mumax=mu0; cells=[(a,b,w) for a,b,w in zip(D['t0'],D['t1'],D['om'])]; co=[{k:float(v[i]) for k,v in D.items()} for i in range(len(D['t0']))]; JN=dict(np.load(SCR+'joints.npz')); assert np.array_equal(JN['ed'],ed) and tc<=TC; LE=float(JN['LE']); tot={}
    def fac(D2,g,x,t): T=tau_of(t,P); return (1+T*T*D2)*(1+tt*(g+x))+2*mumax*tt*T*T*D2
    # (1)
    t0=ed[0]; y0=np.tensordot((-1.)**np.arange(c.shape[1]),c[0],1); d=y0-cone; m=(d.shape[-1]-1)//2; rest=float((abs(d)*50*(np.maximum(abs(np.arange(-m,m+1))[:,None],abs(np.arange(-m,m+1))[None])>16)).sum()); print('part of y(t0) - C outside the box 16 (times 50): %.1e'%rest); assert rest<1e-14; cut=lambda x:x[:,m-16:m+17,m-16:m+17]; G=Gr(100)
    from resid_mid import psi3
    C0,C1,C2=G(cut(cone)); d0,d1,d2=G(cut(d)); rms=lambda v:np.sqrt((v*v).sum(0).mean()); e1=l1(d,1)+l1(d); er=2e-13*(l1(cone)+l1(cone,1))**2*3*e1+3*rest*(l1(cone)+l1(cone,1))**2+4e-15;      # 4e-15: rounding of the stored cone and of y(t0) (each <= 2.3e-16 in L^2; |L_C h| <= 5|h|)
    R1=rms(psi3(2*d0,C1,C2)+psi3(C0,d1,C2)+psi3(C0,C1,d2))+er; R2=5*(l1(cone)+l1(cone,1))*e1**2; R3=2*e1**3
    p0=ph(t0); a=.2204; w=D['om'][0]; g=.2204; F1=fac(48.**2*3,g,3.,-60.); tot['cone']=w*F1/p0*(R1/np.sqrt(2*(1-a))+R2/np.sqrt(2*(2-a))+R3/np.sqrt(2*(3-a))); print('t <= %.1f: R1 %.1e R2 %.1e R3 %.1e  contribution %.2e'%(t0,R1,R2,R3,tot['cone']))
    # (2)
    s2=0.; rows=[]; s2o=0.; s2c=0.
    for k,ta,tb_,R,Rt,M in rs['r']:
        k=int(k); assert ta==ed[k] and tb_==ed[k+1]; Hk=JN['H'][k]
        for (a_,b_,w),o in zip(cells,co):
            u0,u1=max(a_,ta),min(b_,tb_)
            if u1-u0<1e-9: continue
            g=max(abs(1-gamf(max(u0,-4.8333333333))),abs(1-gamf(max(u1,-4.8333333333))),0)+.03; D2=3*(1.7321*M*3)**2/3; T=tau_of(max(u0,-60.),P); D2=(3*1.1548*48)**2 if M>=48 else D2; z=((1+T*T*D2)*(R+tt*(g*R+Rt))+2*mumax*tt*T*T*D2*R)*w/lo(u0,u1); dz=corr(o,Hk,Hk[0]+Hk[1],Hk[1]+Hk[2],JN['SY'][k][:4],P,g,max(u0,-60.),lo(u0,u1)); s2o+=(u1-u0)*z*z; s2c+=(u1-u0)*dz*dz; z+=dz; s2+=(u1-u0)*z*z; rows.append((u0,u1,z,R,Rt))
    assert len(rs['r'])==len(ed)-1; tot['middle']=np.sqrt(s2); print('middle part: open elements %.4e, C^1 corrections alone %.2e, together %.4e'%(np.sqrt(s2o),np.sqrt(s2c),np.sqrt(s2))); rows=np.array(rows)
    for a_ in np.arange(-22,TS,2.): i=(rows[:,0]>=a_-1e-9)&(rows[:,0]<a_+2-1e-9); print('   t in [%.0f,%.0f): %.2e'%(a_,a_+2,np.sqrt(((rows[i,1]-rows[i,0])*rows[i,2]**2).sum())),end='')
    # (2') the terms with q: R(ser + q) - R(ser), polynomials in u up to 1e-20 (Taylor in t of the exponentials), values at MU Chebyshev points; relative rounding 1e-9
    G=Gr(160); eq,qc=q['eq'],q['qc']; MU=64; fc=UP/np.cos(np.pi*36/(2*MU)); M=qc.shape[-1]//2; X=[G(x) for x in f]; pr=lambda *a:psi3(*a); s2=0.; big=[]
    assert max(l1(x) for x in qc.reshape((-1,)+qc.shape[2:]))<1e-11
    for k in range(len(eq)-1):
        h=eq[k+1]-eq[k]; w=max(w_ for a_,b_,w_ in cells if b_>eq[k]+1e-9 and a_<eq[k+1]-1e-9); Pq=np.arange(qc.shape[1]); W=[G(x) for x in qc[k]]; best=np.zeros(2)
        for u in np.cos(np.pi*(np.arange(MU)+.5)/MU):
            t=(eq[k]+eq[k+1])/2+h/2*u; e=EPS*np.exp((LAM-1)*t); J=np.arange(len(f)); g=lambda i,c_:sum(a_*x[i] for a_,x in zip(c_,X)); e_=e**J; mj=1-J*l; y=[g(0,e_*mj),g(1,e_),g(2,e_)]; yt=[g(0,-J*l*e_*mj),g(1,-J*l*e_),g(2,-J*l*e_)]
            p0=u**Pq; p1=Pq*u**np.maximum(Pq-1,0)*2/h; p2=Pq*(Pq-1)*u**np.maximum(Pq-2,0)*4/h/h; gg=lambda i,c_:sum(a_*x[i] for a_,x in zip(c_,W)); z=[gg(0,p0+p1),gg(1,p0),gg(2,p0)]; zt=[gg(0,p1+p2),gg(1,p1),gg(2,p1)]
            a=pr(z[0],y[1],y[2])+pr(y[0],z[1],y[2])+pr(y[0],y[1],z[2]); b=sum(pr(*[(zt if i==m_ else z if i==n_ else y)[i] for i in range(3)])+pr(*[(yt if i==m_ else z if i==n_ else y)[i] for i in range(3)]) for m_ in range(3) for n_ in range(3) if m_!=n_)+sum(pr(*[(zt if i==m_ else y)[i] for i in range(3)]) for m_ in range(3)); best=np.maximum(best,[rms(a),rms(b)])
        best=best*fc*(1+1e-6)+1e-20; D2=(2*1.1548*48+90)**2; T=tau_of(eq[k],P); z_=((1+T*T*D2)*(best[0]+tt*(1.2*best[0]+best[1]))+2*mumax*tt*T*T*D2*best[0])*w/lo(eq[k],eq[k+1]); Gk=JN['G'][k]; z_+=max(corr(o,Gk,Gk[0]+Gk[1],Gk[1]+Gk[2],JN['SYs']*(1+1e-6),P,1.2,eq[k],lo(eq[k],eq[k+1])) for o in co if o['t1']>eq[k]+1e-9 and o['t0']<eq[k+1]-1e-9); s2+=h*z_*z_; big.append('%.1e'%best[0])
    tot['q']=np.sqrt(s2); print('\nq: |R(ser+q) - R(ser)| by elements',' '.join(big),end='')
    # (2'') E = the difference (last element) - (series with the exact n, psi, lam) - q at TS, switched off by a cubic on [TS, TS + LE] ; sup of the basis functions on every cell: degree 3, 32 Chebyshev points
    s2=0.; pr_=[]; xs=np.cos(np.pi*(np.arange(32)+.5)/32); fc=UP/np.cos(3*np.pi/64); up=lambda v:np.abs(v).max()*fc; v_,s_=JN['TSv'],JN['TSs']
    for o in co:
        if o['t1']<=TS+1e-9 or o['t0']>=TS+LE-1e-9: continue
        a_,b_=max(o['t0'],TS),min(o['t1'],TS+LE); x=(a_+b_)/2+(b_-a_)/2*xs; x=(x-TS)/LE; B=[1-3*x**2+2*x**3,(-6*x+6*x*x)/LE,(-6+12*x)/LE**2]; Q=[LE*(x-2*x*x+x**3),1-4*x+3*x*x,(-4+6*x)/LE]
        z=corr(o,[up(B[j])*v_+up(Q[j])*s_ for j in range(3)],up(B[0]+B[1])*v_+up(Q[0]+Q[1])*s_,up(B[1]+B[2])*v_+up(Q[1]+Q[2])*s_,JN['SYs']*(1+1e-6),P,1.2,a_,lo(a_,b_)); s2+=(b_-a_)*z*z; pr_.append('%.1e'%z)
    tot['E (TS)']=np.sqrt(s2); print("\nE on [%.2f,%.4f], integrand by cells: %s"%(TS,TS+LE,' '.join(pr_)),end='')
    # (3)
    n=len(f); G=Gr(294); V=lambda x,der:G(x,der); o_=np.load(SCR+'outer_hp.npz'); r0=1.1*(float(o_['rz'])+float(o_['rh'])+2*float(o_['rvb'])); jm=3*(n-1); K=Kseries(f,V,jm); L2=np.sqrt((K**2).sum(1).mean(1)); er1=5*r0; dlt=2e-13                    # enclosure of n, psi with first derivatives; relative rounding of the evaluation
    A=np.array([abs(mu(j))*l1(x) for j,x in enumerate(f)]); B=np.array([l1(x,1) for x in f]); dA,dB=dlt*A,dlt*B; dA[:2]+=er1; dB[:2]+=er1; E=np.convolve(np.convolve(dA,B),B)+2*np.convolve(np.convolve(A,dB),B); L2=(L2+3*E)*UP; L2[:3]=0
    # K_3 ... K_7 again with exact splitting (class Tab of resid_mid.py): pointwise error bounds, errors of n, psi included
    from resid_mid import Tab,triple
    Tb=Tab(294,(f.shape[-1]-1)//2); m=(f.shape[-1]-1)//2; r=np.arange(-m,m+1); fk=[1.,1j*(r[:,None]-r[None]/2),1j*np.sqrt(.75)*np.broadcast_to(r[None],(2*m+1,)*2)]; W=[]
    for j in range(8):
        w_=[]
        for i in range(3): v,e=zip(*[Tb(x*fk[i]) for x in f[j]]); w_.append((np.array(v),np.sqrt((np.array(e)**2).sum(0))*UP+4*U*l1(f[j],min(i,1))+((r0 if i==0 else 4*r0) if j<2 else 0.)))
        W.append(w_)
    K3=None
    for jj in range(3,8):
        s_,er_=0.,0.
        for a_ in range(jj+1):
            for b_ in range(jj+1-a_): v,e=triple(W[a_][0],W[b_][1],W[jj-a_-b_][2]); q_=mu(a_); s_=s_+q_*v; er_=er_+abs(q_)*(e+4*U*np.sqrt((v*v).sum(0)))
        new=(np.sqrt((s_*s_).sum(0).mean())+np.sqrt((er_*er_).mean()))*UP; print('\n   |K_%d| <= %.2e (error part %.1e; before %.1e)'%(jj,new,np.sqrt((er_*er_).mean()),L2[jj]),end=''); L2[jj]=min(L2[jj],new)
        if jj==3: K3=(s_,er_)
    kh=np.fft.fft2(K3[0])/294**2; e3=float(K3[1].max())*UP; r=np.fft.fftfreq(294,1/294); kk=np.sqrt(r[:,None]**2-r[:,None]*r[None]+r[None]**2); a3=np.sqrt((abs(kh)**2).sum(0)); S3=float(np.sqrt((K3[0]**2).sum(0)).max()); nk_=np.sqrt(np.count_nonzero(kk<=3*84.)); S3=min(a3.sum(),nk_*L2[3])+e3; G3=250*S3; e_=EPS*np.exp((LAM-1)*TS); print('\nseries: |K_3| %.1e (error %.0e; bound of the sup %.1e, of the gradient %.1e); sum_{j>=3} eps^j|K_j| at TS: %.2e'%(L2[3],e3,S3,G3,(L2*e_**np.arange(jm+1)).sum()))
    J=np.arange(jm+1); D2=(3*84.)**2; s2=0.
    for a_,b_,w in cells:
        if b_<=TS+1e-9: continue
        e=EPS*np.exp((LAM-1)*a_); z=(L2*e**J*fac(D2,1.2,J*l,a_)).sum()*w/lo(a_,b_); s2+=(b_-a_)*z*z
    tot['series t<6']=np.sqrt(s2); w6,cw=O['om'][0],1.1197; ts=np.linspace(6,300,29401); h=ts[1]-ts[0]; e=EPS*np.exp((LAM-1)*ts); pw=np.exp(1.15*(ts-6))/ph(6.); J=np.arange(4,jm+1); x4=sum(L2[j]*e**j*fac(D2,1.2,j*l,6.) for j in J)*w6*np.exp(l*(ts-6))*pw
    # K_3: mean over T^2 of om^2 |K_3|^2 <= cw^2 [ 3/area int_0^{1.2} min(S, G r)^2 2 pi r dr/(c^2 r^4 + eps^2 b) + S^2/m_out^2 ],  c = .345, b >= 2.3; m >= .5 outside r = 1.2 (outer_nk.out)
    ar=4*np.pi**2*2/np.sqrt(3); rr=np.geomspace(1e-14,1.2,4001); rm=(rr[1:]+rr[:-1])/2; I=np.array([((np.minimum(S3,G3*rr[1:])**2)*2*np.pi*rr[1:]*np.diff(rr)/(.345**2*rr[:-1]**4+x*x*2.3)).sum() for x in e]); x3=cw*np.sqrt(3/ar*I+S3**2/.25)*e**3*pw*fac(D2,1.2,3*l,6.)
    tot['series t>6, j>=4']=np.sqrt((x4[:-1]**2).sum()*h/(1-np.exp(-2*.14*h))*(1-np.exp(-2*.14*h))+x4[-1]**2/.27); tot['series t>6, j=3']=np.sqrt((np.maximum(x3[1:],x3[:-1])**2).sum()*h*1.01+x3[-1]**2/.2); print('   K_3 part: integrand at t = 6, 30, 100, 300: ',x3[[0,2400,9400,-1]],' decay at the end %.4f'%(np.log(x3[-2]/x3[-1])/h))
    eta=np.sqrt(tot['cone']**2+tot['middle']**2+(tot['q']+tot['E (TS)']+tot['series t<6'])**2+(tot['series t>6, j>=4']+tot['series t>6, j=3'])**2)*(1+1e-6)      # disjoint intervals of t in quadrature, overlapping parts by the triangle inequality; 1 + 1e-6: allowance for the rounding of this program (sums of at most 3e4 positive terms, relative error < 1e-11)
    [print('   %-22s %.2e'%kv) for kv in tot.items()]; print('eta <= %.4e'%eta); return eta
if __name__=='__main__':
    D=dict(np.load(SCR+sys.argv[1])); O={k:tuple(v) for k,v in np.load(SCR+sys.argv[2]).items()}; P=tuple(float(x) for x in sys.argv[4:9]); e=main(D,O,dict(r=np.concatenate([np.load(SCR+x)['r'] for x in sys.argv[3].split(',')])),P); a=combine(D,O,P,True)[0]; print('admissible eta %.4e , quotient %.4f'%(a,e/a)); assert e<a
