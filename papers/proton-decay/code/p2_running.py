# Context (true and complete): theoretical particle physics, proton decay in M-theory on G2 manifolds (independent check).
# Two-loop running of the gauge couplings with the top Yukawa coupling, start at 173.1 GeV with the couplings of Martin-Robertson, arXiv 1907.02500, eq. (1.11)
# (input alpha, G_F, M_Z); alternative start: arXiv 1307.3536, eqs. (57)-(60), which takes M_W = 80.384 GeV as input; dependence on alpha_3 and m_t from there.
# two-loop coefficients computed from the field content in every interval, MS-bar -> DR-bar at the scalar mass, short-distance factor A_S integrated along the way.
import sys, numpy as np
sys.dont_write_bytecode=True; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()): import p1_lifetime as P
pi=np.pi; CA=np.array([0,2.,3.])
# fields: (multiplicity, dim3, dim2, Y)
SMF=[(3,3,2,1/6),(3,3,1,2/3),(3,3,1,1/3),(3,1,2,1/2),(3,1,1,1)]
def SC(d3,d2,Y): 
    S=np.array([3/5*Y*Y*d3*d2,(.5 if d2==2 else 0)*d3,(.5 if d3==3 else 0)*d2]); C=np.array([3/5*Y*Y,.75 if d2==2 else 0,4/3 if d3==3 else 0]); return S,C
def nonsusy(weyl,scal,gaug=()):                 # weyl/scal: lists of (mult,d3,d2,Y); gaug: 2 wino, 3 gluino
    b=-11/3*CA; B=-34/3*np.diag(CA**2)
    for l,f1,f2,f3 in ((weyl,2/3,10/3,2),(scal,1/3,2/3,4)):
        for m,d3,d2,Y in l:
            S,C=SC(d3,d2,Y); b=b+f1*m*S; B=B+m*(f2*np.diag(CA*S)+f3*np.outer(S,C))
    for g in gaug:
        S=np.zeros(3); S[g-1]=CA[g-1]; b=b+2/3*S; B=B+np.diag(S*CA*16/3)
    return b,B
def susy(chir):
    b=-3*CA; B=-6*np.diag(CA**2)
    for m,d3,d2,Y in chir: S,C=SC(d3,d2,Y); b=b+m*S; B=B+m*(2*np.diag(CA*S)+4*np.outer(S,C))
    return b,B
H=(1,1,2,1/2); HH=[(2,1,2,1/2)]
F5=[(2,3,1,1/3),(2,1,2,1/2)]; F10=[(2,3,2,1/6),(2,3,1,2/3),(2,1,1,1)]; TR=[(2,3,1,1/3)]
bSM,BSM=nonsusy(SMF,[H]); bMS,BMS=susy(SMF+HH)
INPUT='MR'
def start(a3,mt=172.57):
    dt=mt-173.1
    if INPUT=='MR': g3=1.1636241+.00314*(a3-.1181)/.0007-.00046*dt; g2=.64765961+4e-5*dt; gY=.35853877+1.1e-4*dt; yt=.93480082+.00556*dt-.00042*(a3-.1181)/.0007
    elif INPUT=='B':  g3=1.1666+.00314*(a3-.1184)/.0007-.00046*(mt-173.34); g2=.64779+4e-5*(mt-173.34); gY=.35830+1.1e-4*(mt-173.34); yt=.93690+.00556*(mt-173.34)-.00042*(a3-.1184)/.0007
    else:                                          # lifetime.md: alpha = 1/127.951, sin^2 = .23122 at M_Z, six flavours from M_Z
        return 91.1876,np.array([.6*(1-.23122)*127.951,.23122*127.951,1/a3,.98,0.])
    return mt,np.array([4*pi/(5/3*gY**2),4*pi/g2**2,4*pi/g3**2,yt,0.])
def run(wino,glu,hig,sca,a3=.1180,tanb=10.,extra=None,mex=None,yuk=True,tmax=17.6,twoloop=True):
    """returns function t=ln(mu) -> (1/alpha_i, ln A_S) for the light content; extra: list of chiral superfields with mass mex (>= scalar mass)"""
    mt,y=start(a3); t=np.log(mt); ev=sorted([(wino,'w'),(glu,'g'),(hig,'h'),(sca,'s')]+([(mex,'x')] if extra else [])); on=set(); sb=np.sin(np.arctan(tanb)); segs=[]
    if not yuk: y[3]=0
    ev=[(max(m,mt*1.0001),k) for m,k in ev]+[(10**tmax,None)]
    for m,k in ev:
        full={'w','g','h','s'}<=on
        if full: b,B=susy(SMF+HH+(extra if 'x' in on else [])); C=np.array([26/5,6,4.]); ys=(6,13/15,3,16/3); gd=2/3
        else:
            W=list(SMF)+(HH if 'h' in on else []); S=[H]+([H]+SMF if 's' in on else [])
            b,B=nonsusy(W,S,[2]*('w' in on)+[3]*('g' in on)); C=np.array([17/10,3/2,2.]); ys=(9/2,17/20,9/4,8); gd=1.
            assert 'x' not in on
        if not twoloop: B=B*0
        gam=gd*np.array([23/10,9/2,4.])
        def f(t,y,b=b,B=B,C=C,ys=ys,gam=gam):
            a=1/y[:3]; g2=4*pi*a; d=-(b/(2*pi)+B@a/(8*pi**2))+(C*y[3]**2/(32*pi**3) if twoloop else 0)
            return np.concatenate([d,[y[3]/(16*pi**2)*(ys[0]*y[3]**2-ys[1]*g2[0]-ys[2]*g2[1]-ys[3]*g2[2])],[gam@a/(4*pi)]])
        t1=np.log(m)
        if t1>t: s=solve_ivp(f,(t,t1),y,rtol=1e-9,atol=1e-10,dense_output=True); segs.append((t,t1,s.sol)); y=s.y[:,-1].copy(); t=t1
        if k:
            on.add(k)
            if {'w','g','h','s'}<=on and not full and twoloop: y[:3]-=CA/(12*pi); y[3]/=sb
            elif {'w','g','h','s'}<=on and not full: y[3]/=sb
    def F(x):
        for a,b_,s in segs:
            if x<=b_+1e-12: return s(x)
        return segs[-1][2](x)
    F.t0=np.log(start(a3)[0]); F.lt=np.log(91.1876)
    return F
def AS_from_MZ(F,t):                              # adds the stretch M_Z -> m_t (SM, one loop, small)
    a=1/F(F.t0)[:3]; return np.exp(F(t)[4]+np.array([23/10,9/2,4.])@a/(4*pi)*(F.t0-F.lt))
dbT=np.array([2/5,0,1.])
def triplet(F,cap=17.5):                          # FW eq. realfinalform: 1/a_i(M)[light] = 1/a + dbT_i ln(M/m_T)/2pi ; 5,-3,-2 eliminates both
    c=np.array([5,-3,-2.]); h=lambda t:c@F(t)[:3]
    t=brentq(h,np.log(1e11),cap*np.log(10)); y=F(t)[:3]; x=(y[2]-y[1])*2*pi; return np.exp(t),1/y[1],np.exp(t-x)
def cross(F,i,j):
    h=lambda t:F(t)[i]-F(t)[j]
    try: t=brentq(h,np.log(1e11),17.55*np.log(10)); return np.exp(t),1/F(t)[j]
    except ValueError: return np.nan,np.nan
def lsq(F):
    ts=np.linspace(np.log(1e13),17.5*np.log(10),4000); v=[F(t)[:3].var() for t in ts]; k=int(np.argmin(v)); return np.exp(ts[k]),1/F(ts[k])[:3].mean()
Vud=P.Vud
def tau(M,al,L,AS,C=1.,fl=2*Vud**2): return P.tau(C*2*pi*(L*al)**(2/3)/M**2,fl,AS)
LIM=2.4e34
S0=[('all 200 GeV',(200,)*4,2.17e16,1.3e35,2.31),('all 1 TeV',(1e3,)*4,1.45e16,2.8e34,1.08),('all 3 TeV',(3e3,)*4,1.11e16,9.9e33,.64),('all 10 TeV',(1e4,)*4,8.29e15,3.2e33,.37),
    ('wino .6, gluino 2.5, higgsino, scalars 30 TeV',(600,2500,3e4,3e4),1.30e16,2.0e34,.90),('wino .67, gluino 2.5, higgsino, scalars 30 TeV',(670,2500,3e4,3e4),np.nan,np.nan,np.nan),('same, higgsino 1 TeV',(600,2500,1e3,3e4),1.31e16,1.9e34,.90),('split: 1, 3, 1 TeV, scalars 1000 TeV',(1e3,3e3,1e3,1e6),1.15e16,1.2e34,.72)]
if __name__=='__main__':
    print("== 1. two-loop coefficients from the field content: max deviation from the known matrices")
    KSM=np.array([[199/50,27/10,44/5],[9/10,35/6,12],[11/10,9/2,-26]]); KMS=np.array([[199/25,27/5,88/5],[9/5,25,24],[11/5,9,14]])
    print("   SM %.0e, MSSM %.0e ; b_SM = %s, b_MSSM = %s"%(abs(BSM-KSM).max(),abs(BMS-KMS).max(),np.round(bSM,4),np.round(bMS,4)))
    y=start(.1180)[1]; print("   at m_t: 1/alpha = ",np.round(y[:3],3)," y_t = %.4f"%y[3])
    print("== 2. one triplet as the only threshold (FW eq. realfinalform). 'notes' = lifetime.md; M_GUT in GeV, tau in years for C = 1, L = 8")
    print("%-48s| M_GUT notes   here    | 1/alpha  m_T      A_S  | tau notes  here    | C below (2.4e34): notes here  | C below at 7.8e34, 1e35 | L=48: C below"%'superpartners')
    for nm,m,Mn,tn,cn in S0:
        F=run(*m); M,a,mT=triplet(F); A=AS_from_MZ(F,np.log(M)); t=tau(M,a,8,A)
        print("%-48s| %.2e  %.2e  | %.2f  %.1e  %.2f | %.1e  %.1e | %.2f  %.2f | %.2f  %.2f | %.2f"%(nm,Mn,M,1/a,mT,A,tn,t,cn,(t/LIM)**.5,(t/7.8e34)**.5,(t/1e35)**.5,(tau(M,a,48,A)/LIM)**.5))
    print("== 3. one loop: 5/alpha_1 - 3/alpha_2 - 2/alpha_3 depends on the gaugino masses only, M_GUT ~ (M_2 M_3)^(-1/9), tau ~ (M_2 M_3)^(-4/9)")
    c=np.array([5,-3,-2.]); hs=[('wino',nonsusy([],[],[2])[0]+11/3*CA),('gluino',nonsusy([],[],[3])[0]+11/3*CA),('higgsino',nonsusy(HH,[])[0]+11/3*CA),('sfermions+H2',nonsusy([],[H]+SMF)[0]+11/3*CA)]
    print("   c.b: MSSM %.3f, SM %.3f ;"%(c@bMS,c@bSM)," ".join("%s %.3f"%(n,c@v) for n,v in hs)," ; colour triplets %.3f"%(c@dbT))
    def ex(k,base=(3e3,3e3,3e3,3e3),two=True):
        v=[]; 
        for f in (1/1.5,1.5): m=list(base); m[k]*=f; v.append(np.log(triplet(run(*m,twoloop=two))[0]))
        return (v[1]-v[0])/np.log(2.25)
    print("   d ln M_GUT / d ln m at 3 TeV, one loop: wino %.4f gluino %.4f higgsino %.4f scalars %.4f ; two loops: %.4f %.4f %.4f %.4f"%(*[ex(k,two=False) for k in range(4)],*[ex(k) for k in range(4)]))
    F=run(3e3,3e3,3e3,3e3,twoloop=False); print("   all at 3 TeV, one loop only: M_GUT = %.2e, 1/alpha = %.2f"%(triplet(F)[0],1/triplet(F)[1]))
    print("== 4. uncertainties, all at 3 TeV")
    b0=triplet(run(*(3e3,)*4))
    for lab,kw in (('alpha_3 = .1171',dict(a3=.1171)),('alpha_3 = .1189',dict(a3=.1189)),('tan beta = 2',dict(tanb=2.)),('tan beta = 50',dict(tanb=50.)),('no Yukawa',dict(yuk=False))):
        r=triplet(run(*(3e3,)*4,**kw)); print("   %-16s M_GUT %.3e (x %.3f)  m_T %.1e"%(lab,r[0],r[0]/b0[0],r[2]))
    for lab,i in (('start of 1307.3536','B'),('start of scale.py','notes')):
        INPUT=i; r=triplet(run(*(3e3,)*4)); print("   %-18s M_GUT %.3e (x %.3f)  m_T %.1e"%(lab,r[0],r[0]/b0[0],r[2]))
    INPUT='MR'; F=run(*(3e3,)*4)
    for lab,d in (('DR-bar -> MS-bar at M_GUT (1/a_i + C_i/12pi)',CA/(12*pi)),):
        r=triplet(lambda t:np.concatenate([F(t)[:3]+d,[0,0]])); print("   %s: M_GUT x %.3f, tau x %.2f"%(lab,r[0]/b0[0],(r[0]/b0[0])**4))
    print("== 5. mismatch not attributed to one triplet: M_GUT and tau(C=1, L=8) for other definitions")
    for nm,m,*_ in S0:
        F=run(*m); o=[]
        for lab,(M,a) in (('triplet',triplet(F)[:2]),('a1=a2',cross(F,0,1)),('a1=a3',cross(F,0,2)),('a2=a3',cross(F,1,2)),('least sq.',lsq(F))): o.append("%s %.2e (%.1e)"%(lab,M,tau(M,a,8,AS_from_MZ(F,np.log(M)))) if M==M else lab+' none')
        print("   %-46s "%nm+" | ".join(o))
    print("== 6. extra complete SU(5) multiplets (messengers, needed in the models of 244 by anomalies), all superpartners at 3 TeV, one triplet threshold")
    for lab,ex_,mx in (('none',None,None),('5+5bar at 10 TeV',F5,1e4),('2 x (5+5bar) at 10 TeV',F5*2,1e4),('5+5bar at 1e10 GeV',F5,1e10),('10+10bar at 10 TeV',F10,1e4),('5+5bar+10+10bar at 10 TeV',F5+F10,1e4),('5+5bar+10+10bar at 100 TeV',F5+F10,1e5),('5+5bar+10+10bar at 1e8 GeV',F5+F10,1e8)):
        try:
            F=run(*(3e3,)*4,extra=ex_,mex=mx); M,a,mT=triplet(F,17.4); A=AS_from_MZ(F,np.log(M)); t=tau(M,a,8,A); print("   %-30s M_GUT %.2e 1/alpha %.1f m_T %.1e A_S %.2f tau %.1e, C below %.2f"%(lab,M,1/a,mT,A,t,(t/LIM)**.5))
        except Exception as e: print("   %-30s no solution (%s)"%(lab,type(e).__name__))
    print("== 7. superpartners far above the LHC range")
    for lab,m in (('all 100 TeV',(1e5,)*4),('all 1e6',(1e6,)*4),('all 1e8',(1e8,)*4),('all 1e10',(1e10,)*4),('none below 1e13',(1e13,)*4)):
        F=run(*m); M,a,mT=triplet(F); A=AS_from_MZ(F,np.log(M)); t=tau(M,a,8,A); M3,a33=cross(F,1,2); print("   %-16s M_GUT %.2e 1/alpha %.1f m_T %.1e tau %.1e, C below %.4f | a2=a3 at %.1e: tau %.1e"%(lab,M,1/a,mT,t,(t/LIM)**.5,M3,tau(M3,a33,8,AS_from_MZ(F,np.log(M3))) if M3==M3 else np.nan))
    print("== 8. largest M_GUT and tau(C=1, L=8) for gluino and wino at the LHC limits, higgsino 0.2 TeV - 1e6 GeV, scalars 2 TeV - 1e7 GeV")
    for lab,w_,g_ in (('gluino 2.2, wino 0.67 TeV',670,2200),('gluino 3.2, wino 0.67 TeV (HL-LHC gluino reach)',670,3200)):
        b=[]
        for h in (200,1e3,1e4,1e5,1e6):
            for sc in (2e3,1e4,1e5,1e6,1e7):
                F=run(w_,g_,h,sc); M,a,mT=triplet(F); b.append((tau(M,a,8,AS_from_MZ(F,np.log(M))),M,h,sc,mT,1/a))
        print("   %-48s min tau %.2e (M_GUT %.2e, higgsino %.0e, scalars %.0e, m_T %.1e) max tau %.2e (M_GUT %.2e, higgsino %.0e, scalars %.0e, m_T %.1e)"%((lab,)+min(b)[:5]+max(b)[:5]))
    print("== 9. the same spectra with the approximation of scale.py (SM two-loop matrix below the last threshold)")
    g0=nonsusy
    def nonsusy(weyl,scal,gaug=()): b,B=g0(weyl,scal,gaug); return b,BSM
    for nm,m,Mn,*_ in S0[4:]: print("   %-46s M_GUT %.3e (lifetime.md %.2e)"%(nm,triplet(run(*m))[0],Mn))
    print("== 10. c.b for heavy pairs: split 5+5bar and split 10+10bar; 36 ln M_GUT = const - sum (c.db) ln(M_GUT/m)")
    nonsusy=g0
    for lab,f in (('triplet of 5+5bar',TR),('doublet of 5+5bar',[(2,1,2,1/2)]),('u^c of 10+10bar',[(2,3,1,2/3)]),('Q of 10+10bar',[(2,3,2,1/6)]),('e^c of 10+10bar',[(2,1,1,1)])): print("   %-18s %.1f"%(lab,c@(susy(f)[0]+3*CA)))
