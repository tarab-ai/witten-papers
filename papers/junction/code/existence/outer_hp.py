# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""RIGOROUS, sharper enclosures of n = (z,h), psi1 and lam (proof3.md, Section 1): the same Newton-Kantorovich argument as profile.py / outer_data.py, but the
residual is computed with integers (fixed point, 2^-PB), after iterative refinement of the approximate solution.  The norm is ||f|| = sum |f_k| e^{del|k|}, del = 0.1.
Output outer_hp.npz: double centres and radii (the radii contain the rounding of the centres to doubles)."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
from profile import *
PB=150; iv.prec=200; mp.prec=200; ONE=1<<PB
def toint(x):                                                 # interval -> (integer centre, radius as a double, in units of 1)
    lo,hi=mp.mpf(x.a),mp.mpf(x.b); c=int(mp.nint((lo+hi)/2*ONE)); return c,float((hi-lo)/2+mp.mpf(2)/ONE)*1.0001
class H:
    """element of the algebra: integer arrays re, im (times 2^-PB), radius rho in the weighted norm"""
    def __init__(s,A,re,im,rho): s.A,s.re,s.im,s.rho=A,re,im,float(rho)
    def fl(s): f=np.vectorize(lambda q:q/ONE if q else 0.,otypes=[float]); return f(s.re)+1j*f(s.im)
    def cn(s): return (abs(s.fl())*s.A.w).sum()*UP
    def norm(s): return (s.cn()+s.rho)*UP
    def __add__(s,o): return H(s.A,s.re+o.re,s.im+o.im,(s.rho+o.rho)*UP)
    def __sub__(s,o): return H(s.A,s.re-o.re,s.im-o.im,(s.rho+o.rho)*UP)
    def mulint(s,q,rq):                                       # number q 2^-PB +- rq
        n=s.cn(); return H(s.A,(s.re*q)>>PB,(s.im*q)>>PB,((s.rho*(abs(q)/ONE+rq)+n*rq)+2.*s.A.w.sum()/ONE*2)*UP)
    def __mul__(s,o):
        A=s.A; M=A.M; n0=4*M+1
        def conv(x,y):
            acc=np.zeros(n0*n0,object); i,j=np.nonzero(x); k,l=np.nonzero(y)
            if len(i)>len(k): x,y=y,x; i,j,k,l=k,l,i,j
            Y=y[k,l]; pos=k*n0+l
            for u,v in zip(i,j): acc[pos+int(u)*n0+int(v)]+=Y*x[u,v]
            return (acc>>PB).reshape(n0,n0)
        a=conv(s.re,o.re)-conv(s.im,o.im); b=conv(s.re,o.im)+conv(s.im,o.re); f=np.vectorize(lambda q:abs(q/ONE) if q else 0.,otypes=[float]); w=A.weight2(); tot=(f(a)+f(b))*w; box=slice(M,3*M+1); tot[box,box]=0
        return H(A,a[box,box],b[box,box],(tot.sum()+4*w.sum()/ONE*2+s.rho*o.norm()+o.rho*s.cn())*UP)
def const(A,q): re=np.zeros(A.w.shape,object); re[A.M,A.M]=q; return H(A,re,re*0,0.)
def fromd(A,c,rho=0.): f=np.vectorize(lambda t:int(np.ldexp(t,60))<<(PB-60) if abs(t)<1e200 else 0,otypes=[object]); return H(A,f(np.real(c)),f(np.imag(c)),rho)      # a choice (trial values)
def conformal_hp(A):
    M=A.M; al=iv.pi/(3*iv.sqrt(3)); tab={}; c=np.zeros(A.w.shape,object); r=np.zeros(A.w.shape)
    for i,j in zip(*np.nonzero((A.m+A.n)%3==0)):
        N=int(A.N[i,j])
        if N not in tab: tab[N]=toint(iv.exp(-al*N))
        m,n=int(A.m[i,j]),int(A.n[i,j]); q=(m+n)//3; p=m-q; e=1 if p%2==0 and q%2==0 else -1; c[i,j]=e*tab[N][0]; r[i,j]=tab[N][1]
    tail=sum(8*j*float(mp.exp(-mp.pi/(3*mp.sqrt(3))*0.75*j*j+A.dele*1.7321*j)) for j in range(M+1,M+200))*1.01
    rad=((r*A.w).sum()+tail)*UP; z=np.zeros(A.w.shape,object); s=H(A,c,z,rad); cs=np.where(A.m%3==0,2,-1).astype(object); Hh=H(A,c*cs,z,2*rad)
    Q=fromd(A,conformal(A)[2].c); one=const(A,ONE)
    for it in range(4): E=one-Hh*Q; Qn=Q+Q*E; Q=H(A,Qn.re,Qn.im,0.)
    e=(one-Hh*Q).norm(); assert e<1; Hi=H(A,Q.re,Q.im,Q.cn()*e/(1-e)*UP**3); mc=s*Hi; mc=H(A,2*mc.re,2*mc.im,2*mc.rho)
    s3,rs3=toint(iv.sqrt(3)); sg=np.where(A.m%3==0,0,np.where(A.m%3==1,-1,1)).astype(object); D=H(A,c*sg,z,2*rad).mulint(s3,rs3); print('  1/H: defect %.1e   m: radius %.1e'%(e,mc.rho),flush=True); return Hi,mc,D
def solve_hp(A,m2,m2d,Nmax,phase):
    M=A.M; K0=kappa0(); k0,rk=ivd(K0); O=orbits(M,Nmax); n=len(O); O[0]=(1,[(1,0),rot((1,0)),rot(rot((1,0)))]); om=np.exp(2j*np.pi*phase/3); ph=(1,om,om**2); Nv=np.array([o[0] for o in O],float); W=3*np.exp(A.dele*np.sqrt(Nv))*UP
    ii=np.array([[k for k in o] for N,o in O])+M; a0=ii[:,0]    # integer phases: cube root of unity in fixed point
    c3,rc3=toint(iv.mpf(-1)/2); s3,rs3=toint(iv.sqrt(3)/2*(1 if phase==1 else -1)); PH=[(ONE,0),(c3,s3),(c3,-s3)] if phase else [(ONE,0)]*3
    def emb(xr,xi):                                           # integer orbit coordinates -> element (phases to 2^-PB: radius)
        re=np.zeros(A.w.shape,object); im=re.copy()
        for q,(p,r) in enumerate(PH): re[ii[:,q,0],ii[:,q,1]]=(xr*p-xi*r)>>PB; im[ii[:,q,0],ii[:,q,1]]=(xr*r+xi*p)>>PB
        return H(A,re,im,8*A.w.sum()/ONE*4)
    m2c=m2d.c; dif=a0[:,None,None,:]-ii[None,:,:,:]; ok=(abs(dif)<=M).all(-1); B=(np.where(ok,m2c[np.where(ok,dif[...,0]+M,0),np.where(ok,dif[...,1]+M,0)],0)*np.array(ph)[None,None,:]).sum(-1)
    T=B/(k0*Nv[:,None]); w,V=np.linalg.eig(T); j=np.argmax(w.real); x=V[:,j]/V[0,j]; E=1/w[j].real
    J=np.eye(n,dtype=complex)-E*T; J[:,0]=-(T@x); Ai=np.linalg.inv(J); nA=max(1.,((abs(Ai)*W[:,None]).sum(0)/W).max())*UP
    k0i=[toint(1/(K0*int(N))) for N in range(1,3*M*M+1)]; L0=np.vectorize(lambda N,c:k0i[N-1][0] if (N>0 and c) else 0,otypes=[object])(A.N,(A.m+A.n)%3==1); rl=max(r for _,r in k0i)
    def SM(v): p=m2*v; return H(A,(p.re*L0)>>PB,(p.im*L0)>>PB,(p.rho/k0*1.001+p.cn()*rl+4*A.w.sum()/ONE)*UP)
    fd=lambda t:np.array([int(np.ldexp(float(y),200))>>(200-PB) if y else 0 for y in t],object)
    xr,xi=fd(x.real),fd(x.imag); xr[0]=ONE; xi[0]=0; Ei=int(np.ldexp(E,60))<<(PB-60)
    def coords(r): f=r.fl(); return sum(f[ii[:,q,0],ii[:,q,1]]*np.conj(ph[q]) for q in range(3))/3
    for it in range(5):
        v=emb(xr,xi); res=v-SM(v).mulint(Ei,0.); a=coords(res); dx=Ai@a; Ei-=int(fd([dx[0].real])[0]); dx[0]=0; xr=xr-fd(dx.real); xi=xi-fd(dx.imag); print('   refinement %d: residual %.1e'%(it,(abs(a)*W).sum()),flush=True)
    v=emb(xr,xi); SV=SM(v); res=v-SV.mulint(Ei,0.); Y=nA*res.norm()*UP          # crude: ||A|| ||residual||
    # the linear bounds, in doubles, as in profile.solve (m2d: double centre with radius)
    lapinv=np.where((A.m+A.n)%3==1,1/(k0*np.maximum(A.N,1)),0.); relk=(rk/k0+8*U); at=lambda k:(k[0]+M,k[1]+M)
    def SMd(v): p=m2d*v; c=p.c*lapinv; return F(A,c,(p.rho/k0+(abs(c)*A.w).sum()*relk)*UP)
    def embd(x):
        c=np.zeros(A.w.shape,complex)
        for q in range(3): c[ii[:,q,0],ii[:,q,1]]=x*ph[q]
        return c
    def coordsd(c): a=sum(c[ii[:,q,0],ii[:,q,1]]*np.conj(ph[q]) for q in range(3))/3; r=c-embd(a); return a,(abs(r)*A.w).sum()*UP
    def applyA(e,sub): a,r=coordsd(e.c); y=Ai@a; y[sub]-=1; rnd=(abs(Ai)@abs(a)*W).sum()*4*n*U; return ((abs(y)*W).sum()+rnd+r+nA*e.rho)*UP
    Ed=Ei/ONE; vd=A(v.fl(),v.rho); vd.rho+=vd.cnorm()*2*U; Z=applyA(-SMd(vd),0)/W[0]
    for b in range(1,n): t=np.zeros(n); t[b]=1; e=A(embd(t),0.); e.rho=e.cnorm()*8*U; e=e-SMd(e)*Ed; Z=max(Z,applyA(e,b)/W[b])
    R0=np.sqrt(Nmax); a2=abs(m2c)*A.w; best=min(((a2[A.N<=J_*J_].sum()/(k0*(R0-J_)**2)+(a2[A.N>J_*J_].sum()+m2d.rho)/k0)*UP) for J_ in range(1,int(R0))); Zt=nA*abs(Ed)*best*1.0001
    ZZ=max(Z,Zt); Z2=nA*m2d.norm()/k0*1.0001/W[0]*UP; disc=(1-ZZ)**2-4*Z2*Y; assert ZZ<1 and disc>0; r=2*Y/(1-ZZ+np.sqrt(disc))*(1+1e-9)
    print('  orbits %d  ||A|| %.3f  Y %.2e  Z finite %.2e  Z tail %.3f  radius %.2e'%(n,nA,Y,Z,Zt,r),flush=True); return Ei,r/W[0]*UP,H(A,v.re,v.im,v.rho+r)
if __name__=='__main__':
    A=Alg(int(sys.argv[1]),.1); Nm=int(sys.argv[2]); Hi,mc,D=conformal_hp(A); m2=mc*mc; rd=lambda h:(lambda c:(c,(h.rho+(abs(c)*A.w).sum()*4*U)*UP))(h.fl()); c,r=rd(m2); m2d=F(A,c.real,r+(abs(c.imag)*A.w).sum()); out={}
    for nm,ph in (('z',0),('v',1),('vbar',2)):
        E,rE,v=solve_hp(A,m2,m2d,Nm,ph); out[nm]=v; Ev=iv.mpf([mp.mpf(E)/ONE-rE,mp.mpf(E)/ONE+rE]); print(nm,'E =',iv.nstr(Ev,30),' radius %.1e'%v.rho,flush=True)
        if nm=='v': lam=iv.sqrt(iv.mpf(1)/4+Ev)-iv.mpf(1)/2; print('  lam =',iv.nstr(lam,30)); L=ivd(lam)
    z=out['z']; s0=int(z.re.sum()); assert abs(int(z.im.sum()))<1<<30; f=(ONE*ONE)//s0; z=z.mulint(f,2.*z.rho*(f/ONE)**2+1e-40)
    hh=D*Hi; h=H(A,-hh.im,hh.re,hh.rho); zb=H(A,z.re[::-1,::-1],-z.im[::-1,::-1],z.rho); one=z*zb+h*h-const(A,ONE); print('| |z|^2 + h^2 - 1 | <= %.1e  (check, all terms enclosed)'%one.norm())
    d={}
    for nm,x in (('z',z),('h',h),('v',out['v']),('vb',out['vbar']),('m',mc),('m2',m2)): d[nm],d['r'+nm]=rd(x); print(nm,'double centre: radius %.2e'%d['r'+nm])
    d['m'],d['m2']=d['m'].real,d['m2'].real; np.savez(__import__('os').environ.get('JSCR',str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/')+'outer_hp.npz',M=A.M,dele=.1,lam=L[0],rlam=L[1],**d); print('lam = %.17g +- %.1e'%L)
