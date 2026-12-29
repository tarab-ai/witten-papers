# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS: the joint of the middle range and the outer end at t = T2 (proof2.md, Section 4).
(a) sup norm of  dZ = Z(T2-) - (2/sqrt3) W^T (Sig + gam m^2) W ;   (b) sup norms of the change of gauge  N d = nu_out(Wd) + F_al kap^al d + F_t tau d  and of the
defect  P = psi(F_t,F_1,F_2,.) = lam eps^3 *(psi^psi_1^psi_2).      usage: python junction.py T2 M data_file [middle_data]   (default mid_final2 = the frame of outer_frame.py, used on the last six elements)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import outer_cert as oc
from outer_cert import *
import pickle
def layer(X,num,tau,e,nm,L=1024,hl=1/6,weighted=True):
    """sup over T^2 of g^{-1/2} |error form| of the change of gauge in the layer T2-hl <= t <= T2 (cut-off s(t), |s'| <= 2/hl), as coefficients of |grad d|, |d|, |d_t|:
       err = s kap d : (d_al(kap^al d)) P + kap^al d (d_al P)  and  s tau d : (d_t + ..)(s tau d) P + tau d (d_t P),  both for displacement and test field.
       This is the shift  s Delta d,  Delta(t) = y_al(t) kap^al + Y_psi(t) tau :  kap, tau = the functions on T^2 found at T2, constant in t; tangent vectors at the time t.
       The factor 2 covers  sqrt2 |N|  for the displacement (sum over al = 1,2) and the test field, which contributes P d_i(N d) only; checked in layer_frame.py"""
    import outer_const as oct
    F=oct.Fun(nm); h=2*np.pi/L; dl=.6667*h; A=np.arange(L)*h; r=X.r; k1=X.m-X.k/2; k2=np.sqrt(.75)*X.k; ak=np.sqrt(X.N); best=np.zeros(3); fr=lambda v:np.sqrt((v*v).sum((0,1)))
    ev=lambda c,B:(np.exp(1j*np.outer(A,r))@c@np.exp(1j*np.outer(r,B))).real; C=np.concatenate([q.c[:,:,0] for q in num]); er=sum(opn(q.rho) for q in num); lip=lambda j:np.sqrt(((abs(C)*ak**j).sum((-1,-2))**2).sum())
    l1,l2=lip(1),lip(2); tc=tau.c[:,:,0]; t1,t2=[np.sqrt(((abs(tc)*ak**j).sum((-1,-2))**2).sum()) for j in (1,2)]; D2=F.sup('p',2); lam=LAMR[0]
    for i in range(0,L,128):
        B=A[i:i+128]; f=oct.fields(F,A,B,dl); ml,mh=f['m']; Xl,Xh=f['X']; Gl=ml**2+(e*Xl)**2; psi,Psi=f['psi'][1],f['Psi'][1]; n11,gb=f['n11'][1],f['gb'][1]
        a0=fr(ev(C,B))+dl*l1+er; a1=np.hypot(fr(ev(C*1j*k1,B)),fr(ev(C*1j*k2,B)))+dl*l2+100*er; T0=fr(ev(tc,B))+dl*t1+opn(tau.rho); dG=2*mh*n11+e*e*gb
        kp,dk=a0/Gl,a1/Gl+a0*dG/Gl**2; p0=lam*e**3*psi*Psi**2; p1=lam*e**3*(Psi**3+2*psi*Psi*D2); w=2/np.sqrt(Gl) if weighted else 2.+0*Gl      # density 2/sqrt3 G >= G ; weighted=False: |error form| itself
        best=np.maximum(best,[(w*1.4143*p0*kp).max(),(w*(p0*dk+kp*p1+(2/hl+3)*T0*p0)).max(),(w*T0*p0).max()])
    return best*(1+1e-6)
def gauge_sup(X,num,tau,e,nm,L=1024,hl=1/6):
    """rigorous sups over T^2 and over the layer T2-hl <= t <= T2 of  |kap|, |d kap|, |tau|, |d tau|, |Delta|, |d Delta|, |d_t Delta|, |kap|/|d kap| for Delta(t) = y_al(t) kap^al + Y_psi(t) tau,
    y = n + eps(t) psi (F_1 differs by less than 1e-7 with all derivatives used: added)"""
    import outer_const as oct
    F=oct.Fun(nm); h=2*np.pi/L; dl=.6667*h; A=np.arange(L)*h; r=X.r; k1=X.m-X.k/2; k2=np.sqrt(.75)*X.k; ak=np.sqrt(X.N); fr=lambda v:np.sqrt((v*v).sum((0,1))); ev=lambda c,B:(np.exp(1j*np.outer(A,r))@c@np.exp(1j*np.outer(r,B))).real
    C=np.concatenate([q.c[:,:,0] for q in num]); er=sum(opn(q.rho) for q in num); tc=tau.c[:,:,0]; lip=lambda c,j:np.sqrt(((abs(c)*ak**j).sum((-1,-2))**2).sum()); D2=F.sup('p',2); lam=LAMR[0]; et=e*np.exp((1-lam)*hl); q2=np.sqrt(2); best=np.zeros(8)
    val=lambda c,B,j,x:(fr(ev(c,B)) if j==0 else np.hypot(fr(ev(c*1j*k1,B)),fr(ev(c*1j*k2,B))))+dl*lip(c,j+1)+x
    for i in range(0,L,128):
        B=A[i:i+128]; f=oct.fields(F,A,B,dl); ml,mh=f['m']; Xl=f['X'][0]; Gl=ml**2+(e*Xl)**2; psi,Psi,n11=f['psi'][1],f['Psi'][1],f['n11'][1]; dG=2*mh*n11+e*e*f['gb'][1]
        a0,a1,T0,T1=val(C,B,0,er),val(C,B,1,100*er),val(tc,B,0,opn(tau.rho)),val(tc,B,1,100*opn(tau.rho)); kp,dk=a0/Gl,a1/Gl+a0*dG/Gl**2
        dy=q2*np.hypot(mh,et*Psi)+1e-7; ddy=2*n11+2*mh*mh+2*et*D2+1e-7; dyt=(1-lam)*et*q2*Psi+1e-7; Y=1+lam*et*psi+1e-7; dY=q2*(mh+lam*et*Psi)+1e-7; Yt=lam*(1-lam)*et*psi+1e-7
        best=np.maximum(best,[x.max() for x in (kp,dk,T0,T1,dy*kp+Y*T0,ddy*kp+dy*dk+dY*T0+Y*T1,dyt*kp+Yt*T0,kp/dk)])
    return best*(1+1e-6)
def gmin(D,Zg,ks,L=2048):
    """lower bound of g on the elements ks (all t): values and first derivatives of the tau^0 part on an L x L grid, second derivatives by the l^1 norm, the parts tau^p, p > 0, by their norm"""
    r=[]
    for k in ks:
        X=Ctx(48,4); g,_=D.tm(Zg[1:][3*k:3*k+4][:,None],k,.5,.5,X); c=g.c[0,0]; q=X.r; h=2*np.pi/L; E=np.exp(1j*np.outer(np.arange(L)*h,q)); ev=lambda a:(E@a@E.T).real; m,j=X.m,X.k
        d2=(abs(c[0])*(abs(m)+abs(j))**2).sum(); lo=ev(c[0])-h/2*(abs(ev(1j*m*c[0]))+abs(ev(1j*j*c[0])))-(h/2)**2/2*d2; r.append(lo.min()-abs(c[1:]).sum()*UP-g.rho[0,0]-1e-12)
    return min(r)
if __name__=='__main__':
    T2=float(sys.argv[1]); M=int(sys.argv[2]); nm=sys.argv[3]; mid=sys.argv[4] if len(sys.argv)>4 else 'mid_final2'; j0=oc.jets; oc.jets=lambda X:j0(X,nm); D=load(mid+'.npz'); X=Ctx(M,0,L=300); o=model(X,T2,D); f=2/np.sqrt(3); e=o['eps']; lam=LAMR[0]; k=int(np.argmin(abs(D.T-T2)))+1
    Zn=pickle.load(open(SCR+'nodes_40_%s.pkl'%mid,'rb')); gn=Mat(X,Data.pack([Zn['g'][k][:,None]],X).c,0.); gv=gn.v[0,0,0]; print('g(T2): grid minimum %.5f'%gv.min()); print('g >= %.5f on the last four elements (rigorous)'%gmin(D,Zn['g'],range(len(D.ed)-5,len(D.ed)-1)))
    cost=[]
    for c,gam in ((1,-.15),(-1,-1.85)):
        Za=[Data.pack([Zn[c]['Z'][k][a]],X) for a in (0,1)]; Zs=Data.pack([Zn[c]['Zs'][k]],X); d1=[]; dq=0.; de=0.
        for a in (0,1): q=o['S'][a].scale(f)-DM(Za[a]); d1.append(opn(supn(q.m)+q.er)); dq=dq+q.m.c[:,:,0]*(1j*(X.m if a==0 else X.k)/2); de=de+100*opn(q.er)      # (1/2) d_al dZ^al
        # zero order: Sig# d = S^al d_al d + Y d ; Y - (1/2) d_al S^al is symmetric (exact identity), so the symmetric parts are compared
        Y=(o['Y']+o['Y'].T).scale(f/2)+o['mWW'].scale(gam*f); q=Y-DM(Zs); d0=opn(supn(q.m)+q.er)
        x=(1.1548*(d1[0]+d1[1])); da=opn(abs(dq).sum((-1,-2)))*UP+de; print('class %d: |<dZ d,d>| <= %.2e |grad d||d| + %.2e |d|^2 ;  |(1/2) d_al dZ^al| <= %.2e, so |dZ d| <= %.2e |grad d| + %.2e |d|   (correction E3)'%(c,x,d0,da,x,d0+da)); cost.append((d0,d0+da,x))
    (n,n1,n2),(p,p1,p2)=oc.jets(X); N=o['N']; Jm=cross(n)@const(X,Ver); chi=o['chi']; Jc=o['Jc']; tau=n.T@N; X1,X2=n1.T@N,n2.T@N; Xt=const(X,Hor)@N-n@tau; Ft=n+p.scale(lam*e); T1,Tb=n1+chi.scale(e),n2+Jc.scale(e)
    cJ=(-cross(Jm@p))@Xt; num=[(T.T@N)-(ch.T@cJ).scale(.5*lam*e*e)-(T.T@Ft)@tau for T,ch in ((T1,chi),(Tb,Jc))]; gm=2.29*e*e
    s0=np.hypot(*[np.sqrt((supn(q.m)**2).sum()) for q in num]); s1=np.hypot(*[np.sqrt((q.m.norm()**2*0+(abs(q.c)*X.ring).sum((-1,-2,-3))**2).sum()) for q in num])*1.1548*1.1548
    print('gauge: |num| <= %.2e, |grad num| <= %.2e ; |kap| <= %.2e'%(s0,s1,s0/gm),' |tau| <= %.2e'%np.sqrt((supn(tau.m)**2).sum()))
    print('gauge layer, g^{-1/2}|error|: <= %.1e |grad d| + %.1e |d| + %.1e |d_t|'%tuple(layer(X,num,tau,e,nm)))
    er=layer(X,num,tau,e,nm,weighted=False); print('gauge layer, |error| without weight: <= %.1e |grad d| + %.1e |d| + %.1e |d_t|'%tuple(er))
    # (c) F_psi minus the trigonometric polynomial used on the last element (|k| <= 24), values and first derivatives, sup norm
    q=np.load(SCR+nm); Mq=int(q['M']); r=np.arange(-Mq,Mq+1); a,b=np.meshgrid(r,r,indexing='ij'); K=np.sqrt(a*a-a*b+b*b); hi=K>24; err=float(q['rz']+q['rh']+2*e*q['rvb'])*4; t=lambda c,j:(abs(c)*K**j*hi).sum()
    dF=[1.5*(t(q['z'],j)+t(q['h'],j)+2*e*t(q['vb'],j))+err*(1 if j<2 else 15) for j in (0,1,2)]; print('F_psi - F: |.| <= %.2e, |grad .| <= %.2e  (enclosure radii and rounding included)'%tuple(dF[:2])); d=D.T[k-1]-D.T[k-4]; print('cubic interpolation of e^{(lam-1)t} on the last element (length %.4f): relative error <= %.1e'%(d,(abs(lam-1)*d)**4/384+1e-15))
    print('defect |P| <= lam eps^3 |psi| max|psi_al|^2 <= %.2e'%(lam*e**3*3.6*2.5**2))
    # (c') effect of  F -> F_1 = F + s (F_psi - F) , s = s(t) on the last three elements (length 1/12, |s'| <= 24), on the form Q; |psi(a,b,c,.)| <= |a||b||c|
    from mid_cert import cell,qcoef
    X4=Ctx(100,4); Z_={'g':Zn['g'][1:]}; nk=len(D.ed)-1; h=1.1548; w=np.poly(D.xi); wd=abs(np.polyval(np.polyder(w),np.linspace(0,1,4001))).max()*1.01
    for c in (1,-1): Z_[c]={a_:b_[1:] for a_,b_ in Zn[c].items()}
    sp=lambda m:opn(np.minimum(m.norm(),supn(Mat(Ctx(100,0,L=420),m.c[:,:,:1],m.rho+abs(m.c[:,:,1:]).sum((-1,-2,-3)))))); best={1:np.zeros(3),-1:np.zeros(3)}; best_Z={c:np.zeros(6) for c in (1,-1)}; ks_=gauge_sup(X,num,tau,e,nm); sk,sdk,st,sdt,D0_,D1_,Dt_,_=ks_; nrm=0.; ex=np.zeros(3)
    print('shift Delta(t) = y_al(t) kap^al + Y_psi(t) tau on the layer: |kap| <= %.2e |d kap| <= %.2e |tau| <= %.2e |d tau| <= %.2e ; |Delta| <= %.2e  |d Delta| <= %.2e  |d_t Delta| <= %.2e ; |kap|/|d kap| <= %.3f'%tuple(ks_)); np.savez(SCR+'junction_gauge.npz',sups=ks_)
    for kk in range(nk-4,nk):
        ln=D.ed[kk+1]-D.ed[kk]; ek=EPS*np.exp((lam-1)*D.ed[kk])*3.7; f4=abs(lam-1)**4*ek; de=dF[0]*1.05+(ln**4/384)*f4+1e-12; dt_=de*(1+24)+abs(lam-1)*dF[0]+f4*wd*ln**3/24+1e-12; d1_=1.16*(1.05*dF[1]+3*(ln**4/384)*f4)+1e-12
        oo,gg,zz=cell(D,Z_,kk,.5,.5,X4); dn=D.tm(D.N[3*kk:3*kk+4],kk,.5,.5,X4); nN,nNt=sp(dn[0]),sp(dn[1]); nNa,nNb=[sp(Mat(X4,dn[0].c,0.).d(i))+1e-9 for i in (0,1)]
        y,yt=D.tm(D.F[3*kk:3*kk+4],kk,.5,.5,X4); fa,fb=[sp(Mat(X4,y.c,0.).d(i))+1e-9 for i in (0,1)]; ft=sp(y+yt)
        # (b), what is not in layer(): F_1 - F_psi =: del with |del| <= de, |d_al del| <= d1_, |d_t del| <= dt_, |d_t d_al del| <= dt1, |dd del| <= d2_ .  Normal part tau d_t del of the shift against the tangents
        # of F_1; L_{F_1} - L_{F_psi} on V = Y_psi tau s d; P(F_1) - P(F_psi) in the kap-part (sup norms of all factors; y_al <= 2.6, dd y <= 9, |Y| <= 1.2, |dY| <= 2.6, |Y_t| <= .1)
        dt1=1.16*((1+24)*(1.05*dF[1]+3*(ln**4/384)*f4)+abs(lam-1)*dF[1]+3*f4*wd*ln**3/24)+1e-12; d2_=1.35*(1.05*dF[2]+9*(ln**4/384)*f4)+1e-12; nrm=max(nrm,st*dt_); ya,dd_,Y_,dY_=2.6,9.,1.2,2.6
        dP=(dt_+de)*ya**2+2*Y_*ya*d1_; dP1=(dt1+d1_)*ya**2+2*(dt_+de)*dd_*ya+2*Y_*(d2_*ya+dd_*d1_)+2*dY_*ya*d1_; w2=2*ya*d1_; w3=2*((dt_+de)*ya+Y_*d1_)
        ex=np.maximum(ex,2*np.array([1.5*sk*dP+w3*Y_*st, 1.5*(sdk*dP+sk*dP1)+w2*st*(15*Y_+.1)+w3*(dY_*st+Y_*sdt), w2*Y_*st]))
        m1=(fa+fb)*d1_*1.01; mab=(max(fa,fb)*dt_+ft*d1_)*1.01; aa,a0=[opn(np.minimum(oo[q].norm(),supn(Mat(Ctx(100,0,L=600),oo[q].c[:,:,:1],oo[q].rho+abs(oo[q].c[:,:,1:]).sum((-1,-2,-3)))))) for q in ('Aa','A0')]; ra=nN*nN*(mab+m1*aa); r0=nN*nN*m1*(1+a0)+nN*(m1*nNt+mab*(nNa+nNb))
        for c in (1,-1): qcoef(oo,gg,zz[c],X4,40); p_=qcoef.parts; za,ba,z0,b0=p_[6:10]; best_Z[c]=np.maximum(best_Z[c],[za+ba,z0+b0,p_[13],p_[14],opn(oo['Y'].norm()),opn(gg.norm())]); best[c]=np.maximum(best[c],[2.3*(za+ba)*2*h*ra,2.3*((za+ba)*r0+(z0+b0)*2*h*ra),2.3*(z0+b0)*r0]) if kk>=nk-3 else best[c]
        print('  element %d: |N| %.2f |N_t| %.2f |N_a| %.2f |A^a| %.1f |A^0| %.1f |Z^T Y| %.0f %.0f  |d F_t| %.1e'%(kk,nN,nNt,nNa,aa,a0,za,z0,dt_))
    for c in (1,-1): print("class %d: F -> F_1 changes Q by at most %.1e |grad d|^2 + %.1e |grad d||d| + %.1e |d|^2"%((c,)+tuple(best[c])))
    print('(b) normal part of the shift: |tau||d_t(F_1 - F_psi)| <= %.1e ; error terms with F_1 - F_psi: %.1e |grad d| + %.1e |d| + %.1e |d_t|'%((nrm,)+tuple(ex)))
    # budget (corrections E3, G1, S3): (a) trace inequality with the part kt g|d_t|^2 of kap g|d_t|^2; (b) error form eps(d) = e0|grad d| + e1|d| + e2|d_t| (factor 1.2402: eps^3 on the layer) changes A by
    # M_1^{-1}(eps_0 - eps_1 A), so eps' = (e0 + e2 al)|grad d| + (e1 + e2 a0)|d| ; cost (2/(1-kap)) (|Z^T M_1^{-1}| + kap |g A^T M_1^{-1}|) eps' + kap/(1-kap) g |M_1^{-1}|^2 eps'^2 ; (c) as printed
    def budget(kt,lam_,txt):
        for c,(d0,d0a,x) in zip((1,-1),cost):
            za,z0,al,a0,iv,gx=best_Z[c]; e0,e1,e2=1.2402*er+ex; e0,e1=e0+e2*al,e1+e2*a0; k=2/.9*(1+1e-3); k2=.1/.9*gx*iv**2*1.01; g0=.00242; co=(6*d0+d0a**2/(kt*g0),6*x+2*x*d0a/(kt*g0),x*x/(kt*g0)); b_=(k*z0*e1+k2*e1*e1,k*(za*e1+z0*e0)+2*k2*e0*e1,k*za*e0+k2*e0*e0); c_=tuple(best[c][::-1]); t=[co[i]+b_[i]+c_[i] for i in range(3)]
            print('%s, class %d, cost of the joint (|d|^2, |grad d||d|, |grad d|^2): (a) %.1e %.1e %.1e  (b) %.1e %.1e %.1e  (c) %.1e %.1e %.1e ; |grad d||d| <= %.1f |grad d|^2 + %.3f |d|^2 ; total %.4f |d|^2 + %.4f |grad d|^2'%((txt,c)+co+b_+c_+(lam_,.25/lam_,t[0]+t[1]*.25/lam_,t[2]+lam_*t[1])))
    budget(.1,2.,'proof2.md'); budget(.05,.5,'proof3.md, Lemma 4.1 (0.05 g|d_t|^2 kept)')
