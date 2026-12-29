# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). It has nothing to do with cryptography,
# code-breaking or security.
# Referee's own periods near a deep line, from the ACTUAL quadratic differential q = p(x)dx^2/prod(x-w_j), w_0 = 0
# (the author tests (1.1) only on a power series). Tests (1.1), the expansion of tau in Lemma 3.2, and h_*(b^4) near a=u=0.
import mpmath as mp
mp.mp.dps=30
w=[mp.mpf(0),mp.mpf('1'),mp.mpf('1.7'),mp.mpf('2.9'),mp.mpf('3.6'),mp.mpf('5.1')]
def seg(fn,p,q):            # int_p^q fn(x,sx) dx, sqrt-singular at both ends: x = p+(q-p) sin^2, fn gets (x, sqrt((x-p)(q-x)))
    d=q-p
    return mp.quad(lambda t: fn(p+d*mp.sin(t)**2,d*mp.sin(t)*mp.cos(t))*2*d*mp.sin(t)*mp.cos(t),[0,mp.pi/4,mp.pi/2],method='gauss-legendre')
def rest(x,skip):           # prod_{j not in skip} sqrt(x-w_j), upper side of the real axis
    r=mp.mpc(1)
    for j,c in enumerate(w):
        if j in skip: continue
        d=mp.mpc(x)-c
        r*= mp.sqrt(d) if (mp.im(d)!=0 or mp.re(d)>=0) else 1j*mp.sqrt(-mp.re(d))
    return r
def roots(B,C):
    s=mp.sqrt(B*B-4*C); r=[(-B+s)/2,(-B-s)/2]; return sorted(r,key=abs)
def gammaone(A,B,C):        # rows: cycles [w1w2],[w2w3],[w3w4],[w4w5]; columns Z, d/dA, d/d(AB), d/d(AC) for p = A x^2+ B1 x + C1
    s1,s2=roots(B,C); out=[]
    for j in range(1,5):
        p,q=w[j],w[j+1]
        def base(x,sr):     # sqrt(p)/..: sqrt(A) x sqrt((1-s1/x)(1-s2/x)) ; sqrt((x-w_j)(x-w_{j+1})) = i*sr
            P=mp.sqrt(A)*x*mp.sqrt(1-s1/x)*mp.sqrt(1-s2/x)
            return P, 1j*sr*rest(x,(j,j+1))
        row=[2*seg(lambda x,sr:(lambda P,R:P/R)(*base(x,sr)),p,q)]
        for k in (2,1,0): row.append(2*seg(lambda x,sr:(lambda P,R:x**k/(2*P*R))(*base(x,sr)),p,q))
        out.append(row)
    return out
def gammazero(A,B,C,loc=False):   # arcs [0,s1],[s1,s2]; loc: q=(x^2+Bx+C)dx^2/x
    s1,s2=roots(B,C); out=[]
    G=(lambda x:mp.mpf(1)) if loc else (lambda x: rest(x,(0,)))
    sA=mp.mpf(1) if loc else mp.sqrt(A)
    # sqrt(p/x) with p=(x-s1)(x-s2)
    row=[]
    f1=lambda x,sr:(sr*mp.sqrt(s2-x), x)     # on [0,s1]: sqrt((x)(s1-x))=sr ; sqrt(p/x)= sr*sqrt(s2-x)/x  up to a constant sign
    row.append(2*seg(lambda x,sr: sA*sr*(mp.sqrt(s2)*mp.sqrt(1-x/s2))/x/G(x),0,s1))
    for k in (2,1,0): row.append(2*seg(lambda x,sr: x**k/(2*sA*sr*(mp.sqrt(s2)*mp.sqrt(1-x/s2))*G(x)),0,s1))
    out.append(row); row=[]
    row.append(2*seg(lambda x,sr: 1j*sA*sr/(mp.sqrt(s1)*mp.sqrt(x/s1))/G(x),s1,s2))
    for k in (2,1,0): row.append(2*seg(lambda x,sr: x**k/(2j*sA*sr*(mp.sqrt(s1)*mp.sqrt(x/s1))*G(x)),s1,s2))
    out.append(row); return out
def solve_global(T,a,u):     # find B,C with Z_c(global)=Z_c(local a,u), c in Gamma_0
    A=mp.mpf(T)**2; loc=gammazero(None,a,u,True); G0=rest(mp.mpf(0),(0,))
    # leading order: q ~ A/G0^2 (x^2+Bx+C)/x ; x -> mu x with mu^3 A/G0^2=1
    mu=(G0**2/A)**(mp.mpf(1)/3); B=a*mu; C=u*mu**2; sgn=[1,1]
    for it in range(12):
        g=gammazero(A,B,C)
        if it==0: sgn=[1 if abs(g[i][0]/loc[i][0]-1)<abs(g[i][0]/loc[i][0]+1) else -1 for i in (0,1)]
        J=mp.matrix(2,2); r=mp.matrix(2,1)
        for i in (0,1):
            r[i]=sgn[i]*g[i][0]-loc[i][0]; J[i,0]=sgn[i]*g[i][2]*A; J[i,1]=sgn[i]*g[i][3]*A
        d=mp.lu_solve(J,-r); B+=d[0]; C+=d[1]
        if abs(d[0]/B)+abs(d[1]/C)<mp.mpf(10)**-22: break
    return A,B,C,sgn,loc
def data(T,a,u):
    A,B,C,sg,loc=solve_global(T,a,u); g0=gammazero(A,B,C); g1=gammaone(A,B,C)
    c=[[sg[i]*z for z in g0[i]] for i in (0,1)]
    a1,b1=g1[0],g1[1]; a2=[p+q for p,q in zip(g1[2],g1[0])]; b2=g1[3]
    return dict(A=A,B=B,C=C,loc=loc,c=c,a1=a1,b1=b1,a2=a2,b2=b2)
row=lambda r: mp.matrix([[r[1],r[2],r[3]]])
print("1. (1.1): d_{Z_2}Z_g, eps d_a Z_g, d_u Z_g at (a,u) fixed; differences to the largest T, divided by eps^2 (first two), value/eps (third)")
tab=[]
aa,uu=mp.mpc('1.3','.2'),mp.mpc('.31','.12')
for T in (10**4,10**5,10**6,10**7,10**11):
    D=data(T,aa,uu); L=D['loc']
    # d(a,u) = Mloc^{-1} dZ_c
    Ml=mp.matrix([[L[0][2],L[0][3]],[L[1][2],L[1][3]]]); Mc=mp.matrix([[*row(D['c'][0])],[*row(D['c'][1])]]) if False else mp.matrix(2,3)
    for i in (0,1):
        for j in range(3): Mc[i,j]=D['c'][i][1+j]
    dau=Ml**-1*Mc                                  # 2x3
    X=mp.matrix(3,3)
    for j in range(3): X[0,j]=D['a1'][1+j]; X[1,j]=dau[0,j]; X[2,j]=dau[1,j]   # rows dZ_2=d a1, da, du
    Xi=X**-1; Z2=D['a1'][0]; eps=1/mp.cbrt(abs(Z2))
    vals=[]
    for nme in ('b1','a2','b2'):
        r=row(D[nme])*Xi; vals.append((r[0],r[1]*eps,r[2]))
    # tau in coordinates (Z_c1 ; a1, a2), dual to c1 is c2
    P=mp.matrix(3,3); Q=mp.matrix(3,3)
    for j in range(3):
        P[0,j]=D['c'][0][1+j]; P[1,j]=D['a1'][1+j]; P[2,j]=D['a2'][1+j]
        Q[0,j]=D['c'][1][1+j]; Q[1,j]=D['b1'][1+j]; Q[2,j]=D['b2'][1+j]
    tau=Q*P**-1; tauloc=L[1][3]/L[0][3]
    tab.append((eps,vals,tau,tauloc))
ref=tab[-1]
for eps,vals,tau,tl in tab[:-1]:
    print("  eps = %s :"%mp.nstr(eps,4)," |dZ2-part|/eps^2",[mp.nstr(abs(v[0]-r[0])/eps**2,4) for v,r in zip(vals,ref[1])]," |a-part|/eps^2",[mp.nstr(abs(v[1]-r[1])/eps**2,4) for v,r in zip(vals,ref[1])]," |u-part|/eps",[mp.nstr(abs(v[2])/eps,4) for v in vals])
print("2. tau of M in (Z_1;Z_2,Z_3) against tau of W_a (Lemma 3.2)")
for eps,vals,tau,tl in tab[:-1]:
    sy=max(abs(abs(tau[0,1])-abs(tau[1,0])),abs(abs(tau[0,2])-abs(tau[2,0])),abs(tau[1,2]-tau[2,1]))
    print("  eps = %s : symmetry defect %s ; |tau_11-tau(W_a)|/eps^2 = %s ; |tau_12|/eps, |tau_13|/eps = %s, %s ; |tau_jk - limit|/eps (jk>1) = %s"%(mp.nstr(eps,4),mp.nstr(sy,2),mp.nstr(abs(tau[0,0]-tl)/eps**2,5),mp.nstr(abs(tau[0,1])/eps,5),mp.nstr(abs(tau[0,2])/eps,5),mp.nstr(max(abs(tau[i,j]-ref[2][i,j]) for i in (1,2) for j in (1,2))/eps,4)))
print("   eigenvalues of Im tau of the block Gamma_1 at eps=0:",[mp.nstr(z,5) for z in mp.eigsy(mp.matrix([[mp.im(ref[2][1,1]),mp.im(ref[2][1,2])],[mp.im(ref[2][1,2]),mp.im(ref[2][2,2])]]),eigvals_only=True)])
print("3. local family at a=0: Im(d_uZ_1 conj d_uZ_2)|u|^(1/2) (this is the du dubar coefficient of h_*(omega^2)):")
def arc0(p,q):              # 2 int_0^p d_u eta, eta = sqrt(x(x-p)(x-q))/x dx (arcs from the pole to each zero; at a=0 the arc [s1,s2] meets x=0)
    return 2*seg(lambda x,sr: 1/(2j*sr*mp.sqrt(-q)*mp.sqrt(1-x/q)),mp.mpc(0),p)
for u in ('1e-1','1e-4','1e-8'):
    s1,s2=roots(mp.mpf(0),mp.mpc(u)*mp.expjpi('.3')); v=abs(mp.im(arc0(s1,s2)*mp.conj(arc0(s2,s1))))
    print("   |u| =",u,"  value",mp.nstr(v,6),"  times |u|^(1/2):",mp.nstr(v*mp.sqrt(mp.mpf(u)),8))
print("4. |d_aZ_1 d_uZ_2-d_aZ_2 d_uZ_1| for the 6-point family x(x^2+ax+u):",[mp.nstr(abs(L[0][2]*L[1][3]-L[1][2]*L[0][3]),12) for L in (gammazero(None,mp.mpc(a),mp.mpc(u),True) for a,u in ((1,.1),(1.3,.2+.1j),(-.4,.7)))])
