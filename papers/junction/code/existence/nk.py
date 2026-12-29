# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""Combination of the constants (proof3.md, Sections 4-6): delta_0, delta_1, B, C and the admissible size of the residual, as explicit functions of the
free parameters  tau(t) (scale of Lambda = 1 - tau^2 Lap), tau_t.  All sups over t: maxima over the cells of const_mid.py (t <= 6) and the values at t = 6 of the
outer constants (outer_nk.py), which are multiplied by exponentials whose total growth rate is checked to be <= 0.
usage: python nk.py const_mid.npz [outer_nk.npz] ; parameters below or by optimisation (argument 'opt')"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
SCR=__import__('os').environ.get('JSCR',str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/'); LAM=0.56970062421587819; EPS=.40925; l=1-LAM; UP=1+1e-9
def gamf(t): g0=-.15+.7*(1-np.tanh((t+1)/2)); x=np.clip(t-4,0,1); return -.15+(g0+.15)*(1-x**3*(10-15*x+6*x*x))
class Phi:                                                   # phi' = (gam - 1) phi, phi(T0) = 1
    def __init__(s): s.t=np.linspace(-30,14,440001); g=gamf(np.maximum(s.t,-4.8333333333333)); c=np.cumsum(np.r_[0,(g[1:]+g[:-1])/2-1])*(s.t[1]-s.t[0]); s.l=c-c.max()
    def __call__(s,t): return np.exp(np.interp(t,s.t,s.l))
def tau_of(t,P): tc,tb,mu0=P[:3]; x=np.clip(t-tb,0,None); I=np.where(x<1,x*x/2,x-.5); return tc*np.exp(-mu0*I)
def combine(D,O,P,verbose=False):
    """D: dict of arrays per cell (t<=6), O: dict of the outer constants at t = 6 (value, growth) ; P = (tau_c, t_b, mu0, tau_t, alpha)"""
    tc,tb,mu0,tt,al=P; t0,t1=D['t0'],D['t1']; RA=1e-6; sg=lambda k:-1 if k in ('wmin','nYlo') else 1      # RA: allowance for the rounding of this program. All formulas have fewer than 1e4 operations +,*,/,sqrt,exp,log on positive numbers, arguments of exp <= 200; the only subtractions are 1 - x with 1 - x >= .4; so the relative error is < 1e4*200*2^-53 < 1e-9
    D={k:(v if k in ('t0','t1') else v*(1+sg(k)*RA)) for k,v in D.items()}; O={k:(v[0]*(1+sg(k)*RA),v[1]) for k,v in O.items()}
    n=len(t0); ph=PHI; q={k:v.copy() for k,v in D.items()}
    T0=np.maximum(t0,-60.); th=tau_of(T0,P); tl=tau_of(t1,P)                        # tau decreases: upper value at the left end
    dist=lambda i,j:np.maximum(0,np.maximum(T0[j]-t1[i],T0[i]-t1[j])); i,j=np.meshgrid(np.arange(n),np.arange(n),indexing='ij'); dd=dist(i,j)
    env=lambda x,xo:np.maximum((np.log(x)[None,:]-al*dd).max(1),np.log(xo)-al*(6-t1)); A=np.exp(env(q['ia'],O['ia'][0])); IC=np.exp(env(q['ic'],O['ic'][0])); IB=np.exp(env(q['ib'],O['ib'][0]))
    # append the outer end as one more 'cell' at t = 6 ; growth rates are checked separately
    ap=lambda k:np.r_[q[k],O[k][0]] ; Q={k:ap(k) for k in ('q1','q2','q3','q4','q5','q6','q7','q8','q9','q2t','q4t','p1','p1d','p1dd','p1t','p1td','p1tdd','p2','p2d','p2dd','p2t','p2td','p2tdd','om','lx','lt','wmax','gp','cT','ty','tyL','tyt','tytd','tytL','tdL','tdt','tdLt')}; Q['wmin']=np.r_[q['wmin'],O['wmin'][0]]
    Q['gp']=Q['gp']+.002                                    # gam is the piecewise cubic interpolant of the formula in gamf (difference < 1e-5, slopes < 1e-3); phi has the factor 1 + 1e-4 for the same reason
    A,IC,IB=np.r_[A,np.exp(max(np.log(O['ia'][0]),(np.log(q['ia'])-al*(6-t1)).max()))],np.r_[IC,np.exp(max(np.log(O['ic'][0]),(np.log(q['ic'])-al*(6-t1)).max()))],np.r_[IB,np.exp(max(np.log(O['ib'][0]),(np.log(q['ib'])-al*(6-t1)).max()))]
    th=np.r_[th,tau_of(6.,P)]; tl=np.r_[tl,tau_of(6.,P)]; mu=np.r_[np.where(t1<=tb,0,mu0*np.clip(t1-tb,0,1)),mu0]; mup=np.where(mu>0,mu0,0.); phi=(1+1e-4)*np.r_[np.maximum(ph(T0),ph(t1)),ph(6.)]; phi[:-1]=np.where((t0<-2.53)&(t1>-2.54),1.,phi[:-1])
    e1=(1-2*al*tt)**-.5; aw=al+Q['lt'].max(); e1w=(1-2*aw*tt)**-.5; dl=th*Q['lx']; k1=1/(1-dl); k2=1/(1-dl**2); wM=Q['wmax']/IC
    z1=wM*th*A*(mu+tt*(mup+2*mu*mu)*e1); z2=tt*Q['gp']*wM*IB*e1; zeta=z1.max()+z2.max()
    K1=(Q['q9']*th*A*(mu+tt*(mup+2*mu*mu)*e1)).max()+(tt*Q['q9']*Q['gp']*IB*e1).max(); K2=tt*(Q['q5']*A).max()*e1+tt*(Q['q6']*IC).max()*e1w*(1+zeta); s1=1+4.2*mu*tt*max(e1,e1w)
    K3=(A*((th*Q['q1']+th**2*Q['q2'])*s1+tt*e1*(2*mu*th*Q['q1']+th*Q['q7']+2*mu*th**2*Q['q2']+th**2*Q['q2t']))).max(); K4=(1+zeta)*(IC*((th*Q['q3']*k1+th**2*Q['q4']*k2)*s1+1.1*tt*e1w*(2*mu*th*Q['q3']+th*Q['q8']+2*mu*th**2*Q['q4']+th**2*Q['q4t']))).max()
    d1=K1+K2+K3+K4; d0=(D['D1']*A[:-1]+D['D0']*IC[:-1]).max(); d0=max(d0,O['D1'][0]*A[-1]+O['D0'][0]*IC[-1])
    Kx=1.0997/tl+1.4; assert k1.max()<1.1 and k2.max()<1.05;  wm=Q['wmin']/IC; P1=1.5*Q['p1']+th*Q['p1d']+th**2*Q['p1dd']; P2=1.5*Q['p2']+th*Q['p2d']+th**2*Q['p2dd'];      # 6 K_x for the leading term (norm 2 of psi on 2-tensors), 4 K_x for the others
    eb=max(e1,e1w); s=np.sqrt(1/(2*tt)+2*aw*eb**2); m=mu.max(); f3=eb+2*(1+2*m*tt*eb)+2*m*tt*eb+1.15*tt*eb
    B1=(phi*4*Kx*P1*A*A/2).max()*s*f3; B2=(phi*4*Kx*P2*A/wm).max()*s*f3*(1+zeta)**2; B3=tt*s*eb*((phi*4*Kx*(1.5*Q['p1t']+th*Q['p1td']+th**2*Q['p1tdd'])*A*A/2).max()+(phi*4*Kx*(1.5*Q['p2t']+th*Q['p2td']+th**2*Q['p2tdd'])*A/wm).max()*(1+zeta)); B=B1+B2+B3
    f4=2*eb+3*(1+2*m*tt*eb)+2*m*tt*eb+2.3*tt*eb; Cc=5*(phi**2*9*Kx**2*Q['om']/2*A*A/wm).max()*s*s*f4*(1+zeta)
    g=[O[k][1] for k in ('q1','q2','q3','q4','q7','q8','q2t','q4t')]; assert max(g[0],g[2],g[4],g[5])<=mu0+1e-9 and max(g[1],g[3],g[6],g[7])<=2*mu0+1e-9 and O['lx'][1]<=mu0 and -(1+.15)+mu0+max(O['p1'][1],O['wg'][1])+O['p2'][1]<0 and -2*(1.15)+2*mu0+O['om'][1]+O['wg'][1]<0
    r2=np.sqrt(2.); s1t=1+4.2*mu*tt*e1+2*mu*tt*e1          # Lemma 7.1: |q| <= cT |(<q,y_1/w>,<q,y_2/w>,<q,Y/|Y|>)|, q = Theta p, p tangential-free
    fy=tt*r2*Q['lt']*e1+s1t*(r2*th*Q['lx']+th**2*Q['tdL'])+tt*e1*(th*Q['tdt']+th**2*Q['tdLt']); fY=tt*Q['tyt']*e1+s1t*(th*Q['ty']+th**2*Q['tyL'])+tt*e1*(th*Q['tytd']+th**2*Q['tytL']); k0=1/(1-d0); x=1-k0*d1; eta=x*x/(4*k0*k0*B)*.98*(1-RA) if x>0 and d0<1 else 0.; ex=2*eta/max(1-d0-d1,1e-9)
    big=phi*8*Kx*s*f3*ex/Q['wmin']; trv=(Q['cT']*np.hypot(fy+big*A,fY+big*IC*(1+zeta)/min(D['nYlo'].min(),O['nYlo'][0]))).max(); assert trv<1,('Lemma 7.1',trv)
    assert 1.5*Cc*2*eta/max(1-d0-d1,1e-9)<=.02*B or eta==0                 # Proposition 5.3: the cubic term
    if verbose: print('delta_0 %.3f ; delta_1 %.3f = %.3f + %.3f + %.3f + %.3f ; zeta %.3f ; B %.3e = %.2e + %.2e + %.2e ; C %.2e ; Lemma 7.1: %.3f < 1; admissible eta %.3e'%(d0,d1,K1,K2,K3,K4,zeta,B,B1,B2,B3,Cc,trv,eta))
    return eta,dict(d0=d0,d1=d1,B=B,C=Cc,k0=k0,A=A,IC=IC,phi=phi,tau=th)
PHI=Phi()
def outer_guess(D):                                          # floating guess of the outer constants: the last cells
    gr=dict(q1=l/2,q2=l,q3=l/2,q4=l,q5=0,q6=0,q7=l/2,q8=l/2,q9=0,q2t=l,q4t=l,p1=l,p1d=l,p1dd=l,p1t=0,p1td=l,p1tdd=l,p2=0,p2d=l/2,p2dd=l,p2t=0,p2td=l/2,p2tdd=l,om=l,lx=l/2,lt=0,wmax=0,gp=0,ia=0,ic=0,ib=0,D0=0,D1=0); O={k:(D[k][-30:].max()*1.2,v) for k,v in gr.items()}; O['ia']=(37.,0); O['ic']=(5.5,0); O['wmin']=(D['wmin'].min(),0); O['wg']=(1.,l); O['gp']=(0.,0); O['nYlo']=(D['nYlo'].min(),0); O.update({k:(D[k][-30:].max()*1.2,0) for k in ('cT','ty','tyL','tyt','tytd','tytL','tdL','tdt','tdLt','p1td','p1tdd','p2td','p2tdd')}); return O
if __name__=='__main__':
    D=dict(np.load(SCR+sys.argv[1])); O=outer_guess(D) if len(sys.argv)<3 or sys.argv[2]=='opt' else {k:tuple(v) for k,v in np.load(SCR+sys.argv[2]).items()}
    P=(.004,1.,.4,.005,.5)
    if 'opt' in sys.argv:
        rng=np.random.default_rng(0); best=combine(D,O,P)[0]
        for it in range(8000):
            P2=tuple(np.array(P)*np.exp(rng.normal(0,.15,5))*np.array([1,1,1,1,1])); P2=(P2[0],P[1]+rng.normal(0,.3),max(P2[2],l/2+.001),P2[3],P2[4])
            try: e=combine(D,O,P2)[0]
            except AssertionError: continue
            if e>best: best,P=e,P2
    print('tau_c %.5f t_b %.2f mu0 %.3f tau_t %.5f alpha %.3f'%P); combine(D,O,P,True)
