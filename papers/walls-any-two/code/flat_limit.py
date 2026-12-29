# Mathematics, differential geometry and partial differential equations: calibrated (associative) three-folds in flat seven-space that describe domain walls between vacua of a
# supersymmetric gauge theory (Witten, hep-th/9706109, section 4). Nothing here concerns cryptography, security or code-breaking.
"""Start of the homotopy (Lemma 3 of result.md): explicit solution for a -> infinity on |eta| <= eta0: f' = kappa phi, g' = -i conj(kappa) psi, f = A + conj B, g = conj A - B,
 phi = (sinh t)^(-1/2) tanh(t/2)^(l-1/2), psi = (sinh t)^(-1/2) tanh(t/2)^(1/2-l), t = pi z/(2 eta0).  Criteria: boundary values A = 1 (top), B = e^{i pi l} (bottom) to 1e-6; limit e^{i pi l}; u > 0; agreement with strip_solver at a = 1000 to 1e-3.
 Also the obstruction integrals Lambda_kappa on random symmetric data (must vanish to 1e-8), control without symmetry."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
import numpy as np
from scipy.integrate import quad
from strip_solver import Strip,flat
gl,wl=np.polynomial.legendre.leggauss(60)
def FG(l,z,eta0): # integrate from 0 along the ray to z, substitution z = z1 y^p removes the end-point singularity
    c=np.pi/(2*eta0)
    def I(e,ex): # phi for e=l, psi for e=1-l:  sinh^-1/2 tanh^(e-1/2)
        p=1/e; tot=0
        for k in range(8):
            y=(k+(gl+1)/2)/8; w=wl/16; q=z*y**p; t=c*q; th=np.tanh(t/2); sh=np.sinh(t); tot=tot+((th**(e-.5)/np.sqrt(sh))*z*p*y**(p-1)*w).sum()
        return tot
    return I(l,0),I(1-l,0)
for l in (1/3,.25,.1,.4):
    eta0=2.; P,Q=FG(l,1j*eta0,eta0); k=np.exp(-1j*np.pi*l/2); f=k*P; g=-1j*np.conj(k)*Q; N=1/((f+np.conj(g))/2).real
    def AB(z):
        P,Q=FG(l,z,eta0); f=N*k*P; g=-1j*N*np.conj(k)*Q; return (f+np.conj(g))/2,np.conj((f-np.conj(g))/2)
    top=[AB(x+1j*eta0)[0] for x in (.2,.7,2,6)]; bot=[AB(x-1j*eta0)[1] for x in (.2,.7,2,6)]; far=AB(14+0j); us=min((lambda q:(q[0]*q[1]).real/(abs(q[0])**2+abs(q[1])**2))(AB(x+1j*y)) for x in np.linspace(.01,8,40) for y in np.linspace(0,eta0,15))
    S=Strip(1000.,l,2000.,200,50,s0=np.log(2)+6/l); A,B=flat(S); A,B,n,ok=S.solve(A,B); z=S.c*2*np.arctanh(np.exp(S.s[:-1,None]+1j*S.th[None,:])); d=[]
    for i,j in ((120,0),(120,25),(150,10),(170,40),(185,5)):
        q=AB(z[i,j]); d.append(max(abs(q[0]-A[i,j]),abs(q[1]-B[i,j])))
    print('l %.4f  |A-1| on top %.1e  |B-e^{i pi l}| at bottom %.1e  far: |A-1| %.1e |B-..| %.1e  min u/|p|^2 %.3f   against solver a=1000: %.1e'%(l,max(abs(np.array(top)-1)),max(abs(np.array(bot)-np.exp(1j*np.pi*l))),abs(far[0]-1),abs(far[1]-np.exp(1j*np.pi*l)),us,max(d)))
# obstruction: symmetric data on the four quarters built from a random function on x>0, eta>0
rng=np.random.default_rng(1)
for l in (1/3,.2):
    X,Y=np.meshgrid(np.linspace(.05,3,60),np.linspace(.03,1.97,50)); z=X+1j*Y; t=np.pi*z/4; phi=np.sinh(t)**-.5*np.tanh(t/2)**(l-.5); psi=np.sinh(t)**-.5*np.tanh(t/2)**(.5-l)
    a,b=[(rng.normal(size=(4,))@np.array([np.cos(z.real),z.imag,np.sin(z.imag*3),z.real*0+1]).reshape(4,-1)+1j*rng.normal(size=(4,))@np.array([np.sin(z.real),z.imag**2,np.cos(z.imag),z.real]).reshape(4,-1)).reshape(z.shape) for _ in 'ab']
    e=np.exp(-1j*np.pi*l); r=[]
    for kap in (np.exp(-1j*np.pi*l/2),1j*np.exp(-1j*np.pi*l/2)):
        def lam(quart): # values of f_zbar, g_zbar, phi, psi on the quarter
            A_,B_,p_,q_=quart; return (-1j*np.conj(kap)*A_*q_+kap*B_*p_).real.sum()
        q1=(a,b,phi,psi); R2=lambda q:(e*np.conj(q[0]),-np.conj(q[1])/e,np.conj(q[2]),np.conj(q[3]))            # z -> conj z, right half
        R1=lambda q:(-np.conj(q[0]),-np.conj(q[1]),np.conj(q[2])*np.exp(1j*np.pi*(l-1)),np.conj(q[3])*np.exp(-1j*np.pi*l)) # z -> -conj z, upper half
        r.append((lam(q1),lam(q1)+lam(R2(q1)),lam(q1)+lam(R1(q1))))
    print('l %.3f obstruction (one quarter | + R2 | + R1): kappa on e^{-i pi l/2}R: %.2f %.1e %.2f ;  on i e^{-i pi l/2}R: %.2f %.2f %.1e'%(l,*r[0],*r[1]))
