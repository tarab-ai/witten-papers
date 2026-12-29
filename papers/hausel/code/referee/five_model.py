# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (a conjecture of Hausel). It has nothing to do with cryptography, code-breaking or security.
# Referee's own test of five-points.md 2.2 and Lemma 2.5 on the full 8-dimensional model (V_12 not 0, two centres, all periods):
# F(Z1,Z2) = Z1^2 log(Z1/Z2)/(2 pi i) + i Z2^2 M/2 + i m Z1^2/2 + k Z1 Z2,  V = Im F'' + P(Z1,x1) e_11, A_i = Re F''_ij dx_j + delta_i1 a dphi_1.
# 1. Ricci = 0 and |Rm|/log r at random points near and far from the centres; |Rm| V_11 |Z_1|^2 for |Z_1|>1.
# 2. eigenvalues of L_Y g with respect to g. 3. Lemma 2.5 (c): dd^c of functions of b/r^2 near D.
import mpmath as mp, random
mp.mp.dps=40; pi=mp.pi; random.seed(5)
M,m,k,x0,NS=mp.mpf(3),mp.mpf(2),mp.mpc('.4','.7'),mp.mpf('.2'),12
Zt={q:mp.zeta(q,NS+1) for q in (3,5,7,9,11,13)}
def Leg(l,x,r): # r^l P_l(cos) in (x,rho)
    d=mp.sqrt(x*x+r*r); return d**l*mp.legendre(l,x/d) if d else mp.mpf(0)
def Ssum(r,x):
    x=x-mp.nint(x); s=1/mp.sqrt(r*r+x*x)
    for n in range(1,NS+1): s+=1/mp.sqrt(r*r+(x+n)**2)+1/mp.sqrt(r*r+(x-n)**2)-mp.mpf(2)/n
    return s+2*sum(Leg(q-1,x,r)*Zt[q] for q in Zt)
def Sser(r,x): return 2*(mp.log(2)-mp.euler)-2*mp.log(r)+4*sum(mp.besselk(0,2*pi*n*r)*mp.cos(2*pi*n*x) for n in range(1,20))
_h=mp.mpf('.06'); _c=[mp.cosh(j*_h) for j in range(0,75)]
def K(nu,z): # trapezoidal rule for int_0^oo exp(-z cosh s) cosh(nu s) ds (error far below 1e-30 for z>4)
    if z>90: return mp.mpf(0)
    return _h*(mp.exp(-z)/2+mp.fsum(mp.exp(-z*c)*(c if nu else 1) for c in _c[1:]))
def P(r,x): # oscillating part of the two arrays
    if r<mp.mpf('.7'): return sum(Ssum(r,x+s*x0)-2*(mp.log(2)-mp.euler)+2*mp.log(r) for s in (1,-1))/(4*pi)
    return sum(4*sum(K(0,2*pi*n*r)*mp.cos(2*pi*n*(x+s*x0)) for n in range(1,int(90/(2*pi*r))+2)) for s in (1,-1))/(4*pi)
def aP(r,x): # a_x = r P_r, a(r,0)=0
    if r>=mp.mpf('.7'): return -sum(4*sum(r*K(1,2*pi*n*r)*mp.sin(2*pi*n*(x+s*x0)) for n in range(1,int(90/(2*pi*r))+2)) for s in (1,-1))/(4*pi)
    t=0
    for s in (1,-1):
        y=x+s*x0; t+=y/mp.sqrt(r*r+y*y)
        for n in range(1,NS+1): t+=(y+n)/mp.sqrt(r*r+(y+n)**2)+(y-n)/mp.sqrt(r*r+(y-n)**2)
        d2=r*r+y*y                                      # conjugate of r^l P_l: (l/(l+1)) (x r^l P_l - r^2 r^(l-1) P_(l-1))
        t-=sum(2*Zt[q]*mp.mpf(q-1)/q*(y*Leg(q-1,y,r)-d2*Leg(q-2,y,r)) for q in Zt)
    return -t/(4*pi)+x/pi
def data(y):
    Z1,Z2=mp.mpc(y[0],y[1]),mp.mpc(y[3],y[4]); r=abs(Z1)
    t11=(mp.log(Z1/Z2)+mp.mpf(3)/2)/(pi*1j)+1j*m; t12=-Z1/Z2/(pi*1j)+k; t22=(Z1/Z2)**2/(2*pi*1j)+1j*M
    p=P(r,y[2]); a=aP(r,y[2]); dphi=[-y[1]/r**2,y[0]/r**2]
    V=[[mp.im(t11)+p,mp.im(t12)],[mp.im(t12),mp.im(t22)]]
    A=[[a*dphi[0],a*dphi[1],mp.re(t11),0,0,mp.re(t12),1,0],[0,0,mp.re(t12),0,0,mp.re(t22),0,1]]  # dpsi_i+A_i
    return V,A,a
def met(y):
    V,A,a=data(y); D=V[0][0]*V[1][1]-V[0][1]**2; W=[[V[1][1]/D,-V[0][1]/D],[-V[0][1]/D,V[0][0]/D]]; g=mp.zeros(8,8)
    for i in range(2):
        for j in range(2):
            for c in range(3): g[3*i+c,3*j+c]+=V[i][j]
            for p in range(8):
                for q in range(8): g[p,q]+=W[i][j]*A[i][p]*A[j][q]
    return g
def field(y):
    V,A,a=data(y); D=V[0][0]*V[1][1]-V[0][1]**2; Y=[y[0],y[1],-V[1][1]/D*a,y[3],y[4],V[0][1]/D*a,0,0]
    Y[6]=-sum(A[0][q]*Y[q] for q in range(6)); Y[7]=-sum(A[1][q]*Y[q] for q in range(6)); return Y
def curv(y,s1):
    n=8; h=[s1*mp.mpf('1e-9')]*3+[abs(mp.mpc(y[3],y[4]))*mp.mpf('1e-9')]*2+[mp.mpf('1e-9')]*3; g=met(y); gi=g**-1
    act=[0,1,2,3,4]                                     # nothing depends on x2, psi
    def sh(*z):
        w=list(y)
        for i,s in z: w[i]+=s*h[i]
        return met(w)
    gp={i:sh((i,1)) for i in act}; gm={i:sh((i,-1)) for i in act}
    d1=[[[(gp[c][a,b]-gm[c][a,b])/(2*h[c]) if c in act else mp.mpf(0) for c in range(n)] for b in range(n)] for a in range(n)]
    d2={}
    for i in act:
        d2[i,i]=(gp[i]+gm[i]-2*g)/h[i]**2
        for j in act:
            if j>i: d2[i,j]=d2[j,i]=(sh((i,1),(j,1))-sh((i,1),(j,-1))-sh((i,-1),(j,1))+sh((i,-1),(j,-1)))/(4*h[i]*h[j])
    dd=lambda a,b,c,d: d2[c,d][a,b] if (c,d) in d2 else mp.mpf(0)
    G=[[[(d1[a][b][c]+d1[a][c][b]-d1[b][c][a])/2 for c in range(n)] for b in range(n)] for a in range(n)] # G_a,bc
    Gu=[[[mp.fsum(gi[a,e]*G[e][b][c] for e in range(n)) for c in range(n)] for b in range(n)] for a in range(n)]
    L=mp.cholesky(g); Li=L**-1                          # e_i = Li[i,a] d_a is orthonormal
    import numpy as np
    R=np.zeros((n,n,n,n),dtype=object)
    for a in range(n):
        for b in range(a):
            for c in range(n):
                for d in range(c):
                    v=(dd(a,d,b,c)+dd(b,c,a,d)-dd(a,c,b,d)-dd(b,d,a,c))/2+mp.fsum(G[e][b][c]*Gu[e][a][d]-G[e][b][d]*Gu[e][a][c] for e in range(n))
                    R[a,b,c,d]=v; R[b,a,c,d]=-v; R[a,b,d,c]=-v; R[b,a,d,c]=v
    E=np.array([[Li[i,a] for a in range(n)] for i in range(n)],dtype=object)
    for _ in range(4): R=np.tensordot(R,E,axes=([0],[1]))
    Rf=np.array(R,dtype=float); ric=np.einsum('abad->bd',Rf); return float(np.sqrt((Rf**2).sum())),float(np.abs(ric).max())
def lie(y,s1):
    n=8; h=[s1*mp.mpf('1e-9')]*3+[abs(mp.mpc(y[3],y[4]))*mp.mpf('1e-9')]*2+[mp.mpf('1e-9')]*3; g=met(y); Y=field(y); Lg=mp.zeros(8,8); J=mp.zeros(8,8)
    for c in range(5):
        a=list(y); b=list(y); a[c]+=h[c]; b[c]-=h[c]; Lg+=(met(a)-met(b))/(2*h[c])*Y[c]; f1,f2=field(a),field(b)
        for e in range(8): J[c,e]=(f1[e]-f2[e])/(2*h[c])
    Lg+=J*g+g*J.T; Li=mp.cholesky(g)**-1; ev=mp.eigsy((Li*Lg*Li.T+(Li*Lg*Li.T).T)/2,eigvals_only=True); Yn=mp.sqrt(sum(Y[i]*g[i,j]*Y[j] for i in range(8) for j in range(8)))
    return float(min(ev)),float(max(ev)),float(Yn)
if __name__=='__main__':
    e=max(abs(Ssum(mp.mpf('.7'),x)-Sser(mp.mpf('.7'),x)) for x in (mp.mpf('.1'),mp.mpf('.37'))); print("two formulas for the periodic potential agree up to",mp.nstr(e,2))
    h=mp.mpf('1e-9'); print("K0(5), K1(5) check",mp.nstr(K(0,5)-mp.besselk(0,5),2),mp.nstr(K(1,5)-mp.besselk(1,5),2)); print("a_x = r P_r, a_r = -r P_x at (.3,.33): errors",mp.nstr((aP(mp.mpf('.3'),mp.mpf('.33')+h)-aP(mp.mpf('.3'),mp.mpf('.33')-h))/(2*h)-mp.mpf('.3')*(P(mp.mpf('.3')+h,mp.mpf('.33'))-P(mp.mpf('.3')-h,mp.mpf('.33')))/(2*h),2),
        mp.nstr((aP(mp.mpf('.3')+h,mp.mpf('.33'))-aP(mp.mpf('.3')-h,mp.mpf('.33')))/(2*h)+mp.mpf('.3')*(P(mp.mpf('.3'),mp.mpf('.33')+h)-P(mp.mpf('.3'),mp.mpf('.33')-h))/(2*h),2),flush=True)
    print("1./2. |Z_2| | d = distance of X_1 from the centre x_1=x0 (or |Z_1|) | |Rm| | |Rm|/log r | |Rm| V_11 |Z_1|^2 | max |Ric| | min, max eigenvalue of L_Y g | |Y|/r")
    for lr in (2,4,8,16):
        r=mp.mpf(10)**lr; l=mp.log(r)
        for d in (mp.mpf('.02')/l,mp.mpf('.1')/l,1/l,mp.mpf('.15'),mp.mpf('.5'),mp.mpf(3),r/100,r/5):
            u=mp.mpf(random.random())*2*pi; c=mp.mpf(random.uniform(-.9,.9)); w=mp.mpf(random.random())*2*pi
            if d<.3: Z1=d*mp.sqrt(1-c*c); X=x0+d*c
            else: Z1=d; X=mp.mpf(random.random())/2
            y=[Z1*mp.cos(u),Z1*mp.sin(u),X,r*mp.cos(w),r*mp.sin(w),mp.mpf('.3'),mp.mpf('.1'),mp.mpf('.2')]
            Rm,Ric=curv(y,min(d,Z1)); lo,hi,Yn=lie(y,min(d,Z1)); V=data(y)[0][0][0]
            print(f"  1e{lr:<2d} | {mp.nstr(d,2):>8s} | {Rm:.3e} | {Rm/float(l):.3e} | {float(Rm*V*Z1**2) if d>1 else float('nan'):.3f} | {Ric:.0e} | {lo:7.3f} {hi:7.3f} | {Yn/float(r):.3f}",flush=True)
    print("3. dd^c r^2 against omega_app on D-near points, x_1=.45 (far from the centres), |Z_2|=1e4: coefficient V^sf_11=Im tau_11 divided by V_11 of the model")
    r=mp.mpf(10)**4
    for z in ('1','1e-3','1e-10','1e-30','1e-100'):
        y=[mp.mpf(z),mp.mpf(0),mp.mpf('.45'),r,mp.mpf(0),0,0,0]; V=data(y)[0][0][0]; print("   |Z_1| =",z," ratio",mp.nstr((V-P(mp.mpf(z),mp.mpf('.45')))/V,5))
