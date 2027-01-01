# Context (true and complete): pure mathematics and mathematical physics.
# The quartic form T(p,Theta) as a superfield in the SO(10) gauge. Index + = contraction with the tangent vector p (upper components).
#  R_{+a,cd} = P^m f_a^n Rhat_{mn,cd} - rho_{a,cd}(eta) + rho_{+,cd}(eta_a) - S_cd(eta,eta_a),  P^m = p^c f_c^m, eta = P^m E_m, eta_a = f_a^n E_n
#  D_+ X = P^m D_m X - (D_eps X)_{eps=eta} ;  D_eps psi_ab = (1/4) R_ab,cd Gamma^cd eps + (D_a t_b - D_b t_a) eps + [t_a,t_b] eps
#  T = H_ab H^ab + (1/12)(D_+G_+abc)^2 + k psi_+a pslash D_+psi_+^a - (1/4) H_ab G_+^a_cd G_+^bcd + (1/48) G^4
#      + (k/24) psi_+a pslash G_+bcd Gamma^bcd psi_+^a - (k/2) G_+^abc psi_+a pslash Gamma_b psi_+c
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from fields2 import *
RA=[(int(np.nonzero(ieta[a])[0][0]),ieta[a][np.nonzero(ieta[a])[0][0]]) for a in range(11)]   # raising: X^a = w X_{a1}
def raise_(F,sizes,pos):        # raise index number pos of a field with given sizes
    g=np.indices(sizes).reshape(len(sizes),-1); st=np.cumprod([1]+list(sizes[::-1]))[:-1][::-1]; i=(g*st[:,None]).sum(0); a=g[pos]; r=np.array([x for x,_ in RA]); w=np.array([y for _,y in RA])
    return mp(F,i,i+(r[a]-a)*st[pos],w[a],int(np.prod(sizes)))      # value with lower index a1 goes to upper index a : involution up to sign w
def pcon(F,p,n):                # p^a X_{a rest}
    a=np.nonzero(p)[0]; r=np.arange(n); return mp(F,(a[:,None]*n+r).ravel(),np.tile(r,len(a)),np.repeat(p[a],n),n)
QF=None
def qfull():                    # map ordered quadruples -> full (a,b,c,d)
    ia=[];ic=[];cf=[]
    for (a,b,c,d),(i,s) in P4.items(): ia.append(i);ic.append(((a*11+b)*11+c)*11+d);cf.append(s)
    return np.array(ia),np.array(ic),np.array(cf,float)
QF=qfull()
def rot4():                     # sum_i Om_{a_i}^e G_{..e..}: triples Om(a,e upper) x G quad -> quad (lower), optional leg
    ia=[];ib=[];ic=[];cf=[]
    for q,i in qi.items():
        for j in range(4):
            for e in range(11):
                t=list(q); t[j]=e
                if tuple(t) in P4: z,s=P4[tuple(t)]; ia.append(q[j]*11+e); ib.append(z); ic.append(i); cf.append(s)
    return tuple(map(np.array,(ia,ib,ic,cf)))
R4_=rot4()
class TF:
    def __init__(s,F):
        s.F=F; f=F.f; N=s.N=F.N
        z=dict(z=121); d1={d:f.d1({d:f.Om[d]},d,121,1,tr_('pmn,pz->mnz',z=121)) for d in f.Om if f.Om[d] is not None}; d1={d:a for d,a in d1.items() if a is not None and len(a.mono)}
        s.Ou=raise_(F.Om,(11,11,11),2); OO=prod(s.Ou,F.Om,tr_('mce,ned->mncd'),N); s.Rh=lin((1,d1),(1,OO),(-1,reidx(OO,SZ,'mncd->nmcd')))
        s.ea=prod(F.fi,F.E,tr_('am,mx->ax'),N)                                          # eta_a
        s.drG={d:f.dr(f.G[d],d,1) for d in f.G if f.G[d] is not None}; s.drG={d:a for d,a in s.drG.items() if a is not None and len(a.mono)}
        s.drp={d:f.dr(f.psi[d],d,1) for d in f.psi if f.psi[d] is not None}; s.drp={d:a for d,a in s.drp.items() if a is not None and len(a.mono)}
        # D_b G (tangent b): f_b^m ( d_m G + Om_m.G ) - 6k2 eta_b Gamma psi
        ia,ib,ic,cf=R4_; m=np.arange(11)[:,None]; t=Trip(11*330,(m*121+ia).ravel(),np.tile(ib,11),(m*330+ic).ravel(),np.tile(cf,11)); DG=prod(s.Ou,F.G,t,N)
        DG=lin((1,DG),(1,mp(s.drG,np.arange(330),330+np.arange(330),np.ones(330),3630))); DG=prod(F.fi,DG,tr_('am,mq->aq',q=330),N); s.DG=lin((1,DG),(-1,F.dG(s.ea,'a')))
        s.Gf=mp(F.G,*QF,14641)
    def tmap(s,A,legs):          # t_a(G) for a field (leg,quad) -> (leg,a,x,y)
        ia,ic,cf=TM; l=np.arange(legs)[:,None]; return mp(A,(l*330+ia).ravel(),(l*11264+ic).ravel(),np.tile(cf,legs),legs*11264)
    def basis(s,i):              # everything linear in p, for p = unit vector i
        if not hasattr(s,'bas'): s.bas={}; s.tEa=None
        if i in s.bas: return s.bas[i]
        F=s.F;N=s.N; p=np.zeros(11);p[i]=1.; o={}; ps=cln(np.einsum('a,axy->xy',p,G)); Cps=cln(C@ps); ea=s.ea
        P=o['P']=pcon(F.fi,p,11); eta=o['eta']=prod(P,F.E,tr_('m,mx->x'),N); Op=o['Op']=prod(P,s.Ou,tr_('m,mab->ab'),N); o['Sp']=prod(P,F.S,tr_('m,mxy->xy'),N)
        psp=o['psp']=pcon(F.psi,p,352); o['g']=pcon(s.Gf,p,1331)
        ia,ib,ic,cf=R4_; A=prod(Op,F.G,Trip(330,ia,ib,ic,cf),N); P1=o['P1']=mp(P,[1],[0],[1.],1); B=prod(P1,s.drG,tr_('o,q->q',o=1,q=330),N); o['DpG']=lin((1,A),(1,B),(-1,F.dG(eta)))
        V=prod(P,s.Rh,tr_('m,mncd->ncd'),N); V=prod(F.fi,V,tr_('an,ncd->acd'),N); r1=F.rho(eta)
        x=prod(ea,psp,tr_('cx,ay->cab',(CG,'bxy')),N); y=prod(ea,F.psi,T_('cx,aby->cab',(Cps,'xy')),N); rp=lin((.5*k,x),(-.5*k,reidx(x,SZ,'cab->cba')),(-.5*k,y))
        # S_cd(eta,eta_a) with t_b eta_a computed once
        if s.tEa is None: s.tEa=prod(F.tm,ea,tr_('bxy,cy->cbx'),N)
        te=prod(F.tm,eta,tr_('bxy,y->bx'),N); S1=prod(eta,s.tEa,tr_('x,cby->cab',(CG,'axy'),-k),N); S2=prod(ea,te,tr_('cx,by->cab',(CG,'axy'),k),N)
        o['Rp']=lin((1,V),(-1,r1),(1,rp),(-1,S1),(-1,S2)); s.bas[i]=o; return o
    def setp(s,p):
        F=s.F;N=s.N; p=np.asarray(p,float); s.p=p; s.ps=cln(np.einsum('a,axy->xy',p,G)); s.Cps=cln(C@s.ps); ii=[i for i in range(11) if p[i]!=0]
        for i in ii: s.basis(i)
        cmb=lambda nm:lin(*[(p[i],s.bas[i][nm]) for i in ii])
        P=s.P=cmb('P'); s.eta=cmb('eta'); s.Op=cmb('Op'); s.Sp=cmb('Sp'); s.psp=cmb('psp'); s.g=cmb('g'); s.DpG=cmb('DpG'); s.Rp=cmb('Rp'); P1=cmb('P1')
        s.w=pcon(s.Op,p,11); s.Dg=pcon(mp(s.DpG,*QF,14641),p,1331); s.H=mp(s.Rp,*s.hc(p),121); s.tp=pcon(F.tm,p,1024)
        s.Dpsi=lin((1,prod(P1,pcon(s.drp,p,352),tr_('o,bx->bx',o=1),N)),(1,prod(s.w,F.psi,tr_('e,ebx->bx'),N)),(1,prod(s.Op,s.psp,tr_('be,ex->bx'),N)),(1,prod(s.Sp,s.psp,tr_('xy,by->bx'),N)),(-1,s.Deps(s.eta)))
    def hc(s,p):
        a=np.nonzero(p)[0]; g=np.indices((11,11)).reshape(2,-1); return np.concatenate([(g[0]*11+c)*11+g[1] for c in a]),np.tile(g[0]*11+g[1],len(a)),np.repeat(p[a],121)
    def Deps(s,eps):             # (D_eps psi)_{+b}
        F=s.F;N=s.N; M=mp(s.Rp,*s.omb(),11*1024); a=prod(M,eps,tr_('bxy,y->bx'),N)
        t1=s.tmap(s.DpG,1); b=prod(t1,eps,tr_('bxy,y->bx'),N)                          # (D_+ t_b) eps
        t2=mp(s.DG,*s.tpm(),11*1024); c=prod(t2,eps,tr_('bxy,y->bx'),N)   # p^a (D_b t_a) eps
        te=prod(F.tm,eps,tr_('bxy,y->bx'),N); pe=prod(s.tp,eps,tr_('xy,y->x'),N)
        return lin((1,a),(1,b),(-1,c),(1,prod(s.tp,te,tr_('xy,by->bx'),N)),(-1,prod(F.tm,pe,tr_('bxy,y->bx'),N)))
    def omb(s): return OM
    def tpm(s):                 # (b,quad) -> (b,x,y): p^a t_a
        ia,ic,cf=TM; w=s.p[ic//1024]*cf; z=w!=0; b=np.arange(11)[:,None]; return (b*330+ia[z]).ravel(),(b*1024+ic[z]%1024).ravel(),np.tile(w[z],11)
    def pmid(s):
        a=np.nonzero(s.p)[0]; g=np.indices((11,1024)).reshape(2,-1); return np.concatenate([(g[0]*11+c)*1024+g[1] for c in a]),np.tile(g[0]*1024+g[1],len(a)),np.repeat(s.p[a],11*1024)
    def T(s,pieces=None):
        N=s.N; F=s.F; up=lambda X,sz,*pos:(X if not pos else up(raise_(X,sz,pos[0]),sz,*pos[1:])); s3=(11,11,11); s2=(11,11); sx=(11,32)
        gu=up(s.g,s3,0,1,2); g1=up(s.g,s3,1,2); o={}
        o['HH']=prod(s.H,up(s.H,s2,0,1),tr_('ab,ab->'),N)
        o['dGdG']=prod(s.Dg,up(s.Dg,s3,0,1,2),tr_('abc,abc->',coef=1/12),N)
        chi=mp(up(s.psp,sx,0),*s.left(s.Cps),352)                                       # (psi^a C pslash)_y
        o['psidpsi']=prod(chi,s.Dpsi,tr_('ax,ax->',coef=k),N)
        GG=prod(s.g,g1,tr_('acd,bcd->ab'),N); o['HGG']=prod(s.H,up(GG,s2,0,1),tr_('ab,ab->',coef=-.25),N)
        t1,t2=s.tetra(); X=prod(up(s.g,s3,0),s.g,t1,N); o['GGGG']=prod(X,X,t2,N)
        # G^b G^.. : G_abc Gamma^abc psi ; and G^{abc} Gamma_b psi_c
        g3=s.gam3(); M=mp(s.g,*g3,1024); y=prod(M,s.psp,tr_('xy,ay->ax'),N); g1b=up(s.g,s3,1,2); M2=mp(g1b,*s.gam1(),121*1024)   # (a,c,x,y): G_a^{b c} Gamma_b
        z=prod(M2,s.psp,tr_('acxy,cy->ax'),N); o['psiGpsi']=prod(chi,lin((k/24,y),(-.5*k,z)),tr_('ax,ax->'),N)
        s.pieces=o; return lin(*[(1,v) for v in o.values()])
    def tetra(s):               # X_[bc][de] = G_abc G^a_de for b<c, d<e, (bc)<=(de); then (1/48) X_bcde X^bdce
        if not hasattr(TF,'_t4'):
            pr=list(itertools.combinations(range(11),2)); pi={q:i for i,q in enumerate(pr)}; n=55; J={}; ia=[];ib=[];ic=[]
            for i in range(n):
                for j in range(i,n):
                    J[i,j]=len(J); z=J[i,j]
                    for a in range(11): ia.append((a*11+pr[i][0])*11+pr[i][1]); ib.append((a*11+pr[j][0])*11+pr[j][1]); ic.append(z)
            T1=Trip(len(J),np.array(ia),np.array(ib),np.array(ic),np.ones(len(ia)))
            def red(b,c,d,e):
                if b==c or d==e: return None
                w=1
                if b>c: b,c,w=c,b,-w
                if d>e: d,e,w=e,d,-w
                i,j=pi[b,c],pi[d,e]; return (J[min(i,j),max(i,j)],w)
            acc={}
            for b,c,d,e in itertools.product(range(11),repeat=4):
                x=red(b,c,d,e)
                if x is None: continue
                (b1,w1),(c1,w2),(d1,w3),(e1,w4)=RA[b],RA[c],RA[d],RA[e]; y=red(b1,d1,c1,e1)
                if y is None: continue
                q=(min(x[0],y[0]),max(x[0],y[0])); acc[q]=acc.get(q,0)+x[1]*y[1]*w1*w2*w3*w4/48
            q=[(i,j,v) for (i,j),v in acc.items() if abs(v)>1e-15]; TF._t4=(T1,Trip(1,np.array([i for i,_,_ in q]),np.array([j for _,j,_ in q]),np.zeros(len(q),int),np.array([v for _,_,v in q])))
        return TF._t4
    def gg_maps(s):             # (a) X_abde = G_abc G^c_de -> sum Gamma^abd X_abde =: M_e ; (b) Gamma^abc G_abc ; (c) G_def Gamma^de =: N_f
        if not hasattr(TF,'_gm'):
            a,b,d,X,Y=np.nonzero(s._G3u()); e=np.arange(11)[:,None]; m1=(((a*11+b)*11+e).ravel(),((e*11+d)*1024+X*32+Y).ravel(),np.tile(s._G3u()[a,b,d,X,Y],11))
            a,b,X,Y=np.nonzero(G2u); m2=(((a*11+b)*11+e).ravel(),(e*1024+X*32+Y).ravel(),np.tile(G2u[a,b,X,Y],11)); TF._gm=(m1,m2)
        return TF._gm
    def _G3u(s):
        if not hasattr(TF,'_g3u'):
            M=np.zeros((11,11,11,32,32))
            for t,A in gm.asym(3).items():
                for q in itertools.permutations(range(3)): M[tuple(t[i] for i in q)]=round(np.linalg.det(np.eye(3)[list(q)]))*A
            TF._g3u=cln(np.einsum('ad,be,cf,defxy->abcxy',ieta,ieta,ieta,M,optimize=True))
        return TF._g3u
    def Z(s,eta,leg=None):      # Z_eta = <eta,Y psi>, <a,b> = k a^T C pslash b ; eta odd spinor superfield. dict of five pieces with the coefficients of t_invariant.out
        N=s.N; up=raise_; s3=(11,11,11); s2=(11,11); pu=up(s.psp,(11,32),0); eb=mp(eta,*[np.asarray(z) for z in (np.nonzero(s.Cps)[0],np.nonzero(s.Cps)[1],s.Cps[np.nonzero(s.Cps)])],32)  # (eta C pslash)_y
        o={}; f=lambda A,V,t: prod(A,V,t,N)
        gV=lambda A: f(mp(A,*s.hg(),11*1024),pu,tr_('bxy,by->x'))                    # A_ab Gamma^a psi^b
        o['H']=(-.5,gV(s.H)); m1,m2=s.gg_maps(); o['dG']=(-.125,f(mp(s.Dg,*m2,11*1024),pu,tr_('exy,ey->x')))
        GG=f(s.g,up(up(s.g,s3,1),s3,2),tr_('acd,bcd->ab')); o['G2']=(.125,gV(GG))
        u=f(up(s.g,s3,0),pu,tr_('cde,ex->cdx')); o['GGg3']=(-1/16,f(mp(s.g,*m1,121*1024),u,tr_('cdxy,cdy->x')))      # (G_abc Gamma^abd) (G^c_de psi^e)
        y=f(mp(s.g,*m2,11*1024),pu,tr_('exy,ey->x')); o['GGg3g2']=(1/288,f(mp(s.g,*s.gam3(),1024),y,tr_('xy,y->x')))
        return {a:f(eb,v,tr_('x,x->',coef=c*k)) for a,(c,v) in o.items()}
    def hg(s):
        a,X,Y=np.nonzero(Gu); b=np.arange(11)[:,None]; return (a*11+b).ravel(),(b*1024+X*32+Y).ravel(),np.tile(Gu[a,X,Y],11)
    def vel(s):                 # eta with E_+ = pslash eta/2 on the trajectory that stays in the gauge: eta = -2 E_w/Phi
        if not hasattr(s,'_vel'):
            F=s.F; iP=inv(mp(F.e,[120],[0],[1.],1),1,s.N); Ew=mp(F.E,320+np.arange(32),np.arange(32),np.ones(32),32); s._vel=mp(prod(iP,Ew,tr_('o,x->x',o=1),s.N),np.arange(32),np.arange(32),-2*np.ones(32),32)
        return s._vel
    def left(s,M): X,Y=np.nonzero(M); a=np.arange(11)[:,None]; return (a*32+X).ravel(),(a*32+Y).ravel(),np.tile(M[X,Y],11)
    def gam3(s):
        if not hasattr(TF,'_g3'):
            g3=gm.asym(3); M=np.zeros((11,11,11,32,32))
            for t,A in g3.items():
                for q in itertools.permutations(range(3)): M[tuple(t[i] for i in q)]=round(np.linalg.det(np.eye(3)[list(q)]))*A
            M=cln(np.einsum('ad,be,cf,defxy->abcxy',ieta,ieta,ieta,M,optimize=True)); a,b,c,X,Y=np.nonzero(M); TF._g3=((a*11+b)*11+c,X*32+Y,M[a,b,c,X,Y])
        return TF._g3
    def gam1(s):
        if not hasattr(TF,'_g1'): b,X,Y=np.nonzero(G); g=np.indices((11,11)).reshape(2,-1); TF._g1=(((g[0][:,None]*11+b)*11+g[1][:,None]).ravel(),((g[0]*11+g[1])[:,None]*1024+X*32+Y).ravel(),np.tile(G[b,X,Y],121))
        return TF._g1
