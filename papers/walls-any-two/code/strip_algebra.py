# Mathematics, differential geometry and partial differential equations: calibrated (associative) three-folds in flat seven-space that describe domain walls between vacua of a
# supersymmetric gauge theory (Witten, hep-th/9706109, section 4). Nothing here concerns cryptography, security or code-breaking.
"""Pointwise identities used in the proof of Theorem A (result.md), at random points and random associative planes, from the cross product of phi = dx^om + Re(dv dw ds) only.
Failure criterion (fixed before the run): any relative error > 1e-9, or a control < 1e-3.
 (S)  A_mu, B_mu as in the system (S);  (C) Re(A_x B_mu - A_mu B_x) = 0;  (D) -a Im(A_x B_mu - A_mu B_x) = |u_x|^2 = |K|^2 |u_mu|^2 (quotient norm) >= 0
 (V)  phi(K,X,M) = 1 + (D) for X = d/dx, M = d/dmu;  (N) on dA = 0 the conormal derivative of |w|^2 is -2|w|^2 tau_x/|K|;  (H) on A = 1: d_mu Re(zeta) = (a/|K|^2) e^{-2h/a} Im(conj(B) B_x)
 (L)  a dPhi = rotation form: a dPhi(Y) = |K| dlam(-JY) - 2u (Im zeta dh + g_h dx)(Y)/|grad g|^2   (the phase equation without choosing (x,h) as coordinates)"""
import numpy as np
rng=np.random.default_rng(11)
def cross(p,q): # coordinates (x; v, w, s) complex, returned the same way
    (x1,z1),(x2,z2)=p,q; om=lambda y,z: (1j*y*np.conj(z)).sum().real
    c=np.conj(np.cross(z1,z2)); return (om(z1,z2), c+1j*(x1*z2-x2*z1))
ip=lambda p,q: p[0]*q[0]+(p[1]*np.conj(q[1])).sum().real
lin=lambda c,p,d,q:(c*p[0]+d*q[0],c*p[1]+d*q[1])
err=dict.fromkeys(['S','C','D','V','N','H','L'],0.); ctl=[]; mn=9e9
def rel(n,x,y,s=0): err[n]=max(err[n],abs(x-y)/(abs(x)+abs(y)+s+1e-12))
for t in range(20000):
    a=np.exp(rng.normal()); h=rng.normal()*a; V,W=[np.exp(1.5*rng.normal())*np.exp(2j*np.pi*rng.random()) for _ in 'ab']
    K=(0.,np.array([1j*V,-1j*W,1j*a])); k2=ip(K,K); k=np.sqrt(k2); q=np.exp(h/a); gm=np.array([V,-W,a])  # grad mu
    y=rng.normal(size=3)+1j*rng.normal(size=3); y=y*np.exp(rng.normal()); xi=K[1]; y=y-xi*(np.conj(xi)@y)/k2      # u_x: orthogonal (Hermitian) to K, so dmu = 0
    X=(1.,y); M=cross(K,X); M=(M[0]/k2,M[1]/k2)       # M = K x X / |K|^2
    dA=lambda z:(z[0]-V*z[2]/a)/q; dB=lambda z:(z[1]+W*z[2]/a)*q
    dmu=lambda z:(np.conj(gm)@z).real
    rel('V',M[0],0,1); rel('V',dmu(M[1]),1)
    Ax,Bx,Am,Bm=dA(y),dB(y),dA(M[1]),dB(M[1]); Vb,Wb=V.conjugate(),W.conjugate()
    s1=1j/(a*k2)/q*((a*a+abs(V)**2)/q*np.conj(Bx)+V*Wb*q*np.conj(Ax)); s2=-1j/(a*k2)*q*((a*a+abs(W)**2)*q*np.conj(Ax)+Vb*W/q*np.conj(Bx))
    rel('S',Am,s1); rel('S',Bm,s2)
    J=Ax*Bm-Am*Bx; rel('C',J.real,0,abs(J)); D=-a*J.imag; mn=min(mn,D); rel('D',D,(abs(y)**2).sum()); um=M[1]-gm/k2; rel('D',D,k2*(abs(um)**2).sum())
    KX=cross(K,X); rel('V',ip(KX,M),1+D); ctl.append(abs(J.real-J.imag)/abs(J))
    # (N): tau = tx d/dx + Y, dA(Y)=0, dmu(Y)=0, Y orth K
    B=np.array([[1,0,-V/a],np.conj(gm)]); null=np.linalg.svd(B)[2][-1].conj(); Y=null*(rng.normal()+1j*rng.normal()); Y=Y-xi*(np.conj(xi)@Y)/k2; tx=rng.random()
    nu=cross(K,(tx,Y)); rel('N',2*(Wb*nu[1][1]).real/k,-2*abs(W)**2*tx/k,abs(W)*np.sqrt((abs(Y)**2).sum()))
    # (H): A = 1 : V = q real, A_x = 0
    V1=q+0j; B1=W*q; W1=B1/q; Bx1=rng.normal()+1j*rng.normal(); k21=a*a+abs(V1)**2+abs(W1)**2
    A1m=1j/(a*k21)/q*((a*a+q*q)/q*np.conj(Bx1)); B1m=-1j/(a*k21)*V1*W1*np.conj(Bx1); rel('H',(A1m*B1+B1m).real,a/k21/q**2*(np.conj(B1)*Bx1).imag,abs(A1m*B1)+abs(B1m))
    # (L)
    ap,am=V+Wb,V-Wb; gh=.5*(abs(V)**2-abs(W)**2); z=V*W; G2=gh**2+z.imag**2
    def lamphi(p):
        # invariant representative: remove the K-component by the slice sigma = 0
        z3=p[1]; al=z3[2].imag/a; dV=z3[0]-1j*V*al; dW=z3[1]+1j*W*al; dp,dm=dV+np.conj(dW),dV-np.conj(dW); r=dp/ap; s=dm/am; return (r-s).real,(r+s).imag
    for Yv in (X,M):
        JY=cross(K,Yv); JY=(JY[0]/k,JY[1]/k); l1,_=lamphi(JY); _,f=lamphi(Yv); dh=Yv[1][2].real; dx=Yv[0]
        T=(abs(y)**2).sum(); lhs=a*f; r1=-k*l1; r2=-2*z.real*(z.imag*dh+gh*dx)/G2; rel('L',lhs,r1+r2,abs(r1)+abs(r2))
print('max relative errors',{n:'%.1e'%e for n,e in err.items()}); print('min energy density',mn,' control (C) with Im for 0, median',np.median(ctl))
