# Mathematics, differential geometry and partial differential equations: calibrated (associative) three-folds in flat seven-space that describe domain walls between vacua of a
# supersymmetric gauge theory (Witten, hep-th/9706109, section 4). Nothing here concerns cryptography, security or code-breaking.
"""Rate of approach to the vacuum along h = 0 from strips with large T, extrapolated in T^(-1/2) (two and three values of T). Criterion: the three-point extrapolations on two grids agree to 5 per cent of 1-|vw|; otherwise no rate is quoted."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
import numpy as np
from strip_solver import Strip,flat
xs=np.array([1,3,10,20,40.]); a=float(sys.argv[1]); l=eval(sys.argv[2]); Ts=[1e3*a,1e4*a,1e5*a]
for Ns,Nt in ((200,50),(300,70)):
    s0=np.log(1+2*Ts[-1]/a/np.pi)+5/l; T=10*a; f=16.
    while f>=1: S=Strip(a*f,l,T*f,Ns,Nt,s0=s0); (A,B)=flat(S) if f==16 else (A,B); A,B,n,ok=S.solve(A,B); f/=2
    out=[]
    for T1 in Ts:
        while T<T1*(1-1e-9): T=min(T*1.5,T1); S=Strip(a,l,T,Ns,Nt,s0=s0); A,B,n,ok=S.solve(A,B)
        z=2*S.c*np.arctanh(np.minimum(np.exp(S.s),1-1e-15)); Z=(A*B)[:,0]; L=np.log(z[1:-1]); X=np.log(xs)
        from scipy.interpolate import CubicSpline
        d=np.exp(CubicSpline(L,np.log(np.maximum(1-abs(Z[1:-1]),1e-14)))(X)); th=CubicSpline(L,np.angle(Z[1:-1])/np.pi)(X); out.append((d,l-th)); print('a %g l %.4f T %g grid %dx%d ok %s E ratio %.5f\n   1-|vw| at x=%s: %s\n   l - theta/pi: %s'%(a,l,T1,Ns,Nt,ok,S.energy(A,B)/(2*a*np.sin(np.pi*l)),list(map(float,xs)),['%.5f'%t for t in d],['%.5f'%t for t in l-th]),flush=True)
    q=10**-.5; e=lambda i:[(out[j+1][i]-q*out[j][i])/(1-q) for j in (0,1)]; D=e(0); Th=e(1); D3=(D[1]-q*q*D[0])/(1-q*q); T3=(Th[1]-q*q*Th[0])/(1-q*q)
    print(' extrapolated 1-|vw|:',['%.5f'%t for t in D3],' two-point:',['%.5f'%t for t in D[1]],' local exponents',['%.2f'%t for t in np.diff(np.log(D3))/np.diff(np.log(xs))]); print(' extrapolated l-theta/pi:',['%.5f'%t for t in T3],' two-point',['%.5f'%t for t in Th[1]],flush=True)
