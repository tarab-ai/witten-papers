# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS bounds of the constants of proof3.md, Section 5, at the outer end t >= 6, for ALL slopes 0 < eps <= e0 = eps(6), for
y = n + eps psi + eps^2 g_h + eps^3 g_v (g_h, g_v the even and odd rest of the series).  Each constant X(eps) is bounded by X0 (e0/eps)^p; output (X0, p l), l = 1 - lam.
Pointwise functions: values on the grids of const_mid.points plus Taylor radii; near the cores (r <= RC) the quotients |d g_h|/m, |dd n|/m^(1/2), |dd g_h|/m^(1/2) by
their Taylor expansions (d n, d g_h vanish to second order there, because of the isotropy group; dd = second derivatives).
usage: python outer_nk.py mar   (mar = margin of outer_final.py for the kap1 used)   -> outer_nk.npz"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from const_mid import *
from base import PHI
from series import base_fields
PHN=[(i,j,k,float(round(PHI[i,j,k]))) for i,j,k in np.argwhere(abs(PHI)>1e-12)]
def cross(a,b):
    o=np.zeros_like(a)
    for i,j,k,g in PHN: o[k]+=g*a[i]*b[j]
    return o
if __name__=='__main__':
    mar,kap1,gradv,gradh=[float(x) for x in sys.argv[1:5]]; e0=EPS*np.exp((LAM-1)*6)*(1+1e-9); l=1-LAM; fl=Fld(points(((400,99.),(900,.9),(2400,.35),(4800,.12)))); f=np.load(SCR+'fhat.npz')['f']; o=np.load(SCR+'outer_hp.npz'); er=1400*(float(o['rz'])+float(o['rh'])+2*float(o['rvb'])); print('points',len(fl.pa),'e0 %.6f'%e0,'enclosure radii (with derivatives up to order 3) <= %.1e'%er)
    # sup_k k^p e^{-k/10} = (10 p/e)^p : 3.7, 54, 1345 for p = 1, 2, 3
    gh=sum(e0**(j-2)*abs(1.)*f[j] for j in range(2,len(f),2)); J=range(len(f)); no=fro
    # sums over j of eps^{j-2} |d^a f_j|, bounded by the values at e0 (all terms positive): list of (weight function of j) variants
    hy=lambda *v:np.sqrt(sum(x*x for x in v)); lap=lambda c:c*-fl.tab((c.shape[-1]-1)//2)[4]**2
    def jets(c):                                             # upper bounds |d c|, |dd c|, |d Lap c|, |c|, |Lap c|
        u=lambda c,al:(lambda q:no(q[0])+q[1]+er)(fl([c],al)); d1,d2=u(c,(1,)),u(c,(2,)); a,b,d=u(c,(1,1)),u(c,(1,2)),u(c,(2,2)); return dict(d=hy(d1,d2),dd=np.sqrt(a*a+2*b*b+d*d),dL=hy(u(lap(c),(1,)),u(lap(c),(2,))),v=u(c,()),L=u(lap(c),()))
    Jn,Jp=jets(f[0]),jets(f[1]); G={}
    for nm,js,q in (('h',range(2,len(f),2),2),('v',range(3,len(f),2),3)):
        for w in (0,1,2):                                    # weights 1, j, j^2 (t-derivatives)
            tot=None
            for j in js:
                x=jets(f[j]) if (j,) not in G else G[(j,)]; G[(j,)]=x; c=e0**(j-q)*j**w; tot={k:c*v for k,v in x.items()} if tot is None else {k:tot[k]+c*v for k,v in x.items()}
            G[nm,w]=tot
    n1,n2,n0=fl([f[0]],(1,)),fl([f[0]],(2,)),fl([f[0]]); p1,p2=fl([f[1]],(1,)),fl([f[1]],(2,)); mlo=np.maximum(no(n1[0])-n1[1]-er,0); mup=no(n1[0])+n1[1]+er; chi=(p1[0]+cross(n0[0],p2[0]))/2; rc=(p1[1]+p2[1]+n0[1]*no(p2[0]))/2+er; X=no(chi); blo,bup=np.maximum(X-rc,0)**2,(X+rc)**2
    r=np.full(len(fl.pa),9.)
    for j in range(3):
        for u in (-1,0,1):
            for v in (-1,0,1): x=fl.pa-2*np.pi/3*j+2*np.pi*u; y=fl.pb-2*np.pi/3*j+2*np.pi*v; r=np.minimum(r,np.hypot(x,(y+x/2)*2/s3))
    print('b in [%.3f, %.3f]'%(blo.min(),bup.max()),' near the cores (r < 1.2) b >= %.3f; m/r^2 >= %.4f'%(blo[r<1.2].min(),(mlo[(r>.1)&(r<1.2)]/(r+fl.h)[(r>.1)&(r<1.2)]**2).min()))
    print('m >= %.3f at distance >= 1.2 from the cores'%mlo[r+fl.h>=1.2].min())
    # the ring .029 <= r <= .11 around the core 0 (the three cores are equivalent), polar grid: cells of relative size .016 x .016, covering radius <= .0116 r
    ri=.0288*1.016**np.arange(87); th=np.arange(393)*2*np.pi/393; R_,Th=[x.ravel() for x in np.meshgrid(ri,th)]; xa,ya=R_*np.cos(Th),R_*np.sin(Th); assert ri[-1]>.111; Fr_=Fld((xa,ya*np.sqrt(.75)-xa/2,.0116*R_)); m1_,m2_=[Fr_([f[0]],(q,)) for q in (1,2)]; ring=min(((np.maximum(no(v[0])-v[1]-er,0))/(R_*1.0116)**2).min() for v in (m1_,m2_)); assert ring>=.345; print('m/r^2 >= %.4f for .029 <= r <= .11'%ring)
    RC=.03; near=r<=RC; zero=Fld((np.zeros(1),np.zeros(1),np.array([1e-12])))
    def core3(c):
        """at the core d c = 0, dd c = 0 (isotropy group of order 6; for the doubles f_j up to 1e-12, covered by the factor UPR below): A1 = sup_e (sum_k |c_eek|^2)^(1/2), A2 = sup_e (sum_jk |c_ejk|^2)^(1/2)
        over unit vectors e, A4 the Frobenius norm of the fourth derivative at the core, l5 the l1 norm of the fifth derivatives; so |d c| <= (r^2/2)A1 + (r^3/6)A4 + (r^4/24) l5, |dd c| <= r A2 + (r^2/2)A4 + (r^3/6) l5 (Frobenius norms; l5 bounds any D^5 with unit entries, factor 2 for the free indices)"""
        T=[zero([c],q)[0][...,0].ravel() for q in ((1,1,1),(1,1,2),(1,2,2),(2,2,2))]; a=lambda i,j: T[0]*0+T[i+j]
        A1,Am=0.,9e9
        for x in np.linspace(0,np.pi,721):
            C,Sn=np.cos(x),np.sin(x); u1=C*C*T[0]+2*C*Sn*T[1]+Sn*Sn*T[2]; u2=C*C*T[1]+2*C*Sn*T[2]+Sn*Sn*T[3]; v_=np.sqrt((u1*u1).sum()+(u2*u2).sum()); A1,Am=max(A1,v_),min(Am,v_)
        M=np.array([[(T[0]**2+2*T[1]**2+T[2]**2).sum(),(T[0]*T[1]+2*T[1]*T[2]+T[2]*T[3]).sum()],[0,(T[1]**2+2*T[2]**2+T[3]**2).sum()]]); M[1,0]=M[0,1]
        core3.lowest=Am*.9999; Q=[(zero([c],q)[0]**2).sum() for q in ((1,1,1,1),(1,1,1,2),(1,1,2,2),(1,2,2,2),(2,2,2,2))]; A4=np.sqrt(Q[0]+4*Q[1]+6*Q[2]+4*Q[3]+Q[4]); low=max(abs(zero([c],q)[0]).max() for q in ((1,),(2,),(1,1),(1,2),(2,2))); assert low<1e-10*(1+l1_(c)),low
        return A1*1.0001,np.sqrt(np.linalg.eigvalsh(M)[-1])*1.0001,A4*1.0001,2*((np.sqrt((abs(c)**2).sum(0))*zero.tab((c.shape[-1]-1)//2)[4]**5).sum()+er)
    l1_=lambda c:np.sqrt((abs(c)**2).sum(0)).sum(); a1,a2,a4,l5=core3(f[0]); cm=core3.lowest/(2*np.sqrt(2))-RC/6*a4-RC**2/24*l5; print('m >= %.4f r^2 for r <= %.2f'%(cm,RC)); N2c=a2+RC/2*a4+RC**2/6*l5; gA=[(e0**(j-2),core3(f[j])) for j in range(2,len(f),2)]; gA1=[(j*w,x) for (w,x),j in zip(gA,range(2,len(f),2))]; g1t,g2t=sum(w*(x[0]/2+RC/6*x[2]+RC**2/24*x[3]) for w,x in gA1),sum(w*(x[1]+RC/2*x[2]+RC**2/6*x[3]) for w,x in gA1); g1=sum(w*(x[0]/2+RC/6*x[2]+RC**2/24*x[3]) for w,x in gA); g2=sum(w*(x[1]+RC/2*x[2]+RC**2/6*x[3]) for w,x in gA); print('near the cores (r <= %.2f): |dd n| <= %.3f r, |d g_h| <= %.3f r^2, |dd g_h| <= %.3f r'%(RC,N2c,g1,g2))
    dH=lambda c:np.where(near,c*g1/cm,G['h',0]['d']/np.maximum(mlo,1e-9)); Hm=dH(1.); Hmt=np.where(near,g1t/cm,G['h',1]['d']/np.maximum(mlo,1e-9))      # |d g_h| / m , the same with the weights j
    e2=e0*e0; sq=np.sqrt; rho0=1/(np.maximum(mlo,np.where(near,0,mlo))**2+e2*blo); ps=lambda x:float(x.max()*UPR)
    psi0=ps(Jp['v']); t0_=LAM*e0*psi0/2; cw=sq(2/s3)*(1+t0_)/(1-.0100); print('c_om %.4f'%cw)
    # sup over eps <= e0 of (eps/e0)/(m^2+eps^2 b), pointwise: at eps = min(e0, m/sqrt b); written with N2/m^(1/2): N2^2 (eps/e0)/(m^2+eps^2 b) <= N2^2/(2 m sqrt b e0)
    q_far=lambda N2:np.where(mlo/np.maximum(sq(blo),1e-9)>e0,N2**2*rho0,N2**2/(2*np.maximum(mlo,1e-12)*sq(np.maximum(blo,1e-12))*e0)); rr=np.minimum(r+fl.h,RC+fl.h)
    def half(N2,D3): return ps(cw*sq(np.where(near,D3**2/(2*cm*sq(np.maximum(blo,1e-12))*e0),q_far(N2))))
    S=half(Jn['dd'],N2c)+e2*half(G['h',0]['dd'],g2)+ps(cw*e0*(Jp['dd']+e2*G['v',0]['dd'])*sq(rho0))
    Pv=Jp['d']+e2*G['v',0]['d']; RY=ps(cw*sq(np.maximum((sq(2)+e2*Hm)**2,((sq(2)*mup+e2*G['h',0]['d'])**2+e2*Pv**2)*rho0))); om0=ps(cw*sq(rho0)); ymax=ps(sq((sq(2)*mup+e2*G['h',0]['d'])**2+e2*Pv**2)); dd0=ps(Jn['dd']+e0*Jp['dd']+e2*G['h',0]['dd']+e0**3*G['v',0]['dd']); dL0=ps(Jn['dL']+e0*Jp['dL']+e2*G['h',0]['dL']+e0**3*G['v',0]['dL'])
    ser=lambda k,w,a0,a1:a0*Jn[k]+a1*e0*Jp[k]+e2*(G['h',0][k]+w*l*G['h',1][k])+e0**3*(G['v',0][k]+w*l*G['v',1][k])      # |Y|-type sums: |1 + j(lam-1)| <= 1 + j l
    Y0,gY,ddY,lY=[ps(ser(k,1.,1.,1.)) for k in ('v','d','dd','L')]; tt=lambda k,s=1:l*(e0*Jp[k]+e2*G['h',1][k]+e0**3*G['v',1][k])+(l*l*(e0*Jp[k]+e2*G['h',2][k]+e0**3*G['v',2][k]) if s==2 else 0.)
    Yt0,gYt,ddYt,lYt=[ps(tt(k,2)) for k in ('v','d','dd','L')]; RYt=ps(cw*l*(e0*(Jp['d']+e2*G['v',1]['d'])*sq(rho0)+e2*Hmt)); Dt=ps(cw*l*e0*(Jp['dd']+e2*G['v',1]['dd'])*sq(rho0))+l*e2*half(G['h',1]['dd'],g2t); dLt=ps(tt('dL'))
    dw=ps(e2*Hm/sq(2)); Gv=G['v',0]['d']; dw2=ps(e2*Gv*sq(2)*np.minimum(1/np.maximum(sq(blo),1e-9),e0/(2*np.maximum(mlo,1e-9)))); wl=sq(max((1-dw)**2-dw2,0.)); dY=ps(cw*(e2*Hm+e0**3*Gv*sq(rho0))); DY=ps(e2*(G['h',0]['v']+l*G['h',1]['v'])+e0**3*(G['v',0]['v']+l*G['v',1]['v'])); nYlo=float((np.maximum(no(n0[0])-n0[1]-er,0)-e0*Jp['v']-e2*(G['h',0]['v']+l*G['h',1]['v'])-e0**3*(G['v',0]['v']+l*G['v',1]['v'])).min()); print('|Y| >= %.4f'%nYlo)
    O={}; O['ia']=(sq((gradv**2+gradh**2)/(mar*2/s3)),0); C1=2.1; O['ic']=(RY/(sq(2)*cw)*(1+t0_)*(1/sq(kap1*2/s3)+(.15+l*C1)/sq(mar*.38*2/s3)),0); O['ib']=(1.,0)      # placeholder, no bound: I_B enters only in products with gam', and gam' = 0 for t >= 6
    O.update(q1=(RY*gY+Y0*S,l/2),q2=(om0*(lY*ymax+2*gY*dd0+Y0*dL0),l),q3=(sq(2)*S,l/2),q4=(sq(2)*om0*dL0+S*S/(cw*wl),l),q5=(Yt0*RY+Y0*RYt,0),q6=(sq(2)*RYt,0),q7=(RY*gYt+gY*RYt+Yt0*S+Y0*Dt,l/2),q8=(RYt*S/(cw*wl)+sq(2)*Dt,l/2),q9=(RY*ymax/2,0),
        q2t=(om0*(lYt*ymax+lY*ps(tt('d'))+2*gYt*dd0+2*gY*ps(tt('dd'))+Yt0*dL0+Y0*dLt),l),q4t=(sq(2)*om0*dLt+RYt*om0*dL0/(cw*wl)+2*S*Dt/(cw*wl),l),p1=(om0*Y0,l),p1d=(om0*gY,l),p1dd=(om0*lY,l),p1t=(om0*Yt0,0),p1td=(om0*gYt,l),p1tdd=(om0*lYt,l),p2td=(Dt,l/2),p2tdd=(om0*dLt,l),p2=(RY,0),p2d=(S,l/2),p2dd=(om0*dL0,l),p2t=(RYt,0),om=(om0,l),
        wmin=(wl*cw/om0,0),wg=(1.,l),wmax=(ymax/sq(2),0),lx=(S/(sq(2)*cw*wl),l/2),lt=(RYt/(sq(2)*cw*wl),0),gp=(0.,0),nYlo=(nYlo,0),ty=(gY/nYlo,0),tyL=(lY/nYlo,0),tyt=(Yt0/nYlo,0),tytd=(gYt/nYlo,0),tytL=(lYt/nYlo,0),tdL=(om0*dL0/(cw*wl),l),tdt=(Dt/(cw*wl),l/2),tdLt=(om0*dLt/(cw*wl),l),cT=(1.25,0),D0=(dY*sq(2)*(1+dY),0),D1=(DY*RY+Y0*dY,0))
    for k,v in O.items(): print('%-5s %.4g   growth %.3f'%(k,v[0],v[1]))
    print('delta_0 at the outer end <= %.3f'%(O['D1'][0]*O['ia'][0]+O['D0'][0]*O['ic'][0])); np.savez(SCR+'outer_nk.npz',**{k:np.array(v) for k,v in O.items()})
