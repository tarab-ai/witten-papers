# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS check of the layer 35/6 <= t <= 6 (proof2.md, Section 4 (b); proof3.md, Lemma 4.1): the switched frame is  N~(t) = N - s(t) Delta(t),
   Delta(t) = y_al(t) kap^al + Y_psi(t) tau   (kap, tau: functions on T^2, constant in t; tangent vectors at the time t; Y_psi = d_t F_psi/e^t),   |s'| <= 12 (quintic step on length 1/6: 11.25).
The constants of const_mid.py on the cells of the layer are computed again with N~ (values and radii of N, d N, N_t enlarged by the sups of |Delta|, |d Delta|, |d_t(s Delta)| from
junction.py) and compared with the table which nk.py and eta.py use.   usage: python layer_frame.py const_mid_0_400.npz   (needs junction_gauge.npz)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from const_mid import *
if __name__=='__main__':
    tab=np.load(SCR+sys.argv[1]); sk,sdk,st,sdt,d0,d1,dt,rat=np.load(SCR+'junction_gauge.npz')['sups']; dt=12*d0+dt; PT=3.8e-4*1.2402*st*1.001; dF=5e-10; hy=lambda *v:np.sqrt(sum(x*x for x in v)); C=Cells(); fl=Fld(points(((240,99.),(720,.9),(1800,.35)))); worst={}; sN_=np.zeros(3)
    print('|Delta| <= %.2e, |d Delta| <= %.2e, |d_t(s Delta)| <= %.2e, |P||tau| <= %.1e'%(d0,d1,dt,PT))
    for i in range(len(C.L)):
        if C.L[i][2]<=35/6+1e-9: continue
        o=C.get(i); y,yt=o['y'],o['yt']; Y=padd(y,yt); assert o['lay'] and abs(tab['t1'][i]-o['t1'])<1e-12; T=lambda k:float(tab[k][i])
        y1,y2=[fl(y,(a,)) for a in (1,2)]; n1,n2=[fro(v)+r for v,r in (y1,y2)]; ny=hy(n1,n2); w=np.sqrt(hy(*[np.maximum(fro(v)-r,0) for v,r in (y1,y2)])**2/2); vY=fl(Y)
        N,rN=fl(o['N']); dN=[fl(o['N'],(a,)) for a in (1,2)]; Nt=fl(o['Nt']); g,rg=fl(o['g']); g=g.reshape(-1); glo,gup=(g-rg)*(1-1e-5),(g+rg)*(1+1e-5); F1,F2=[fl(o['F'],(a,)) for a in (1,2)]; nN=opn_(N)+rN+d0; sN_=np.maximum(sN_,[nN.max(),hy(opn_(dN[0][0])+dN[0][1],opn_(dN[1][0])+dN[1][1]).max(),(opn_(Nt[0])+Nt[1]).max()])
        S=con2(F1[0],F2[0]); M1=mm(np.swapaxes(N,0,1),mm(S,N)); Mi=np.moveaxis(np.linalg.inv(np.moveaxis(M1,-1,0)),0,-1); a_,b_=opn_(Mi),opn_(mm(Mi,np.swapaxes(N,0,1))); f1,f2=fro(F1[0]),fro(F2[0]); r1,r2=F1[1]+dF,F2[1]+dF; dC=r1*(f2+r2)+f1*r2; n0_=opn_(N); q=a_*((n0_+rN)**2*dC+(2*n0_+rN)*rN*f1*f2)      # as in const_mid.py
        qt=q+a_*2*nN*PT;                   # M_1(N~) - M_1(N) = Delta^T S N + N^T S Delta + Delta^T S Delta
        ot=np.sqrt(gup)*(b_+a_*(rN+d0))/(1-qt)*UPR; o0=np.sqrt(gup)*(b_+a_*rN)/(1-q)*UPR                 # S Delta = P tau: the part y_al kap^al is annihilated exactly
        kap,cd,cg=KAPL,CDL,CGL; w0=np.sqrt(cd+.04*glo); z=np.zeros_like(N); f=np.sqrt(cg*2/s3); J=np.concatenate([np.concatenate([N/f,z,dN[0][0]/w0],1),np.concatenate([z,N/f,dN[1][0]/w0],1)],0); gm=max(abs(x) for x in o['gam'])
        ia=opn_(J)+hy((rN+d0)/f,hy(dN[0][1],dN[1][1],d1)/w0); ic=np.sqrt((nN**2/(kap*glo)+(opn_(Nt[0])+Nt[1]+dt+gm*nN)**2/(cd+.04*glo))*ny**2/2); ib=nN/w0
        d1_,d2_=[fl(padd(y,o['F'],-1.),(a,)) for a in (1,2)]; dy_=fl(padd(Y,padd(o['F'],o['Ft']),-1.)); FY=fl(padd(o['F'],o['Ft'])); nn=lambda q_:fro(q_[0])+q_[1]
        # D0, D1: additional part  g^(1/2)|M_1^{-1}| (|Delta| |D|)  with |D| <= products of norms, and F_1 - F (<= 5e-10 in y_al, 1e-8 in Y)
        add=np.sqrt(gup)*a_/(1-qt)*d0; e0=add*(nn(d1_)*n2+nn(F1)*nn(d2_))/w+ot*dF*(n1+n2)/w; e1=add*hy(nn(dy_)*n2+nn(FY)*nn(d2_),nn(dy_)*n1+nn(FY)*nn(d1_))+ot*(1.5e-8*ny+dF*2*nn(vY))
        dq=T('om')/(o0.max()*UPR)-1; Q_,_=np.linalg.qr(np.moveaxis(N,-1,0)); V7=np.concatenate([Q_,np.stack([(y1[0]/w).T,(y2[0]/w).T,(vY[0]/fro(vY[0])).T],-1)],-1); sm=np.linalg.svd(V7,compute_uv=False)[:,-1]; s_=np.linalg.svd(np.moveaxis(N,-1,0),compute_uv=False)[:,-1]; cT=1/(sm-2*(rN+d0)/(s_-rN-d0)-hy(y1[1],y2[1])/w*3-2*vY[1]/fro(vY[0]))
        R=dict(ia=ia.max()/T('ia'),ic=ic.max()/T('ic'),ib=ib.max()/T('ib'),om=ot.max()/T('om'),cT=cT.max()/T('cT'),ratio_om=((ot/o0).max()-1)/dq,D0=e0.max()/(T('D0')*dq/(1+dq)+1e-7),D1=e1.max()/(T('D1')*dq/(1+dq)+1e-7)); [worst.__setitem__(k,max(v,worst.get(k,0))) for k,v in R.items()]
        print('cell %d t %.4f..%.4f  new/table: '%(i,o['t0'],o['t1'])+' '.join('%s %.5f'%kv for kv in R.items())+'   D0 %.2e + %.1e, D1 %.2e + %.1e'%(T('D0'),e0.max(),T('D1'),e1.max()),flush=True)
    print('sup |N~| <= %.4f, |d N| <= %.3f, |N_t| <= %.3f'%tuple(sN_)); print('the factor 2 in junction.layer: needed for |d|: sqrt2 |N| + sup(|kap|/|d kap|) |d N| = %.3f <= 2 ; for the tau-part 13.2|N| + |N_t| + 1.85|N| = %.1f <= 30'%(1.41422*sN_[0]+rat*(sN_[1]+d1),15.05*sN_[0]+sN_[2]+dt))
    print('largest quotients: '+' '.join('%s %.5f'%kv for kv in worst.items()))
