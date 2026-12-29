# Mathematics, differential geometry and partial differential equations: calibrated (associative) three-folds in flat seven-space that describe domain walls between vacua of a
# supersymmetric gauge theory (Witten, hep-th/9706109, section 4). Nothing here concerns cryptography, security or code-breaking.
"""Uniformity in T (Proposition 7 of result.md), a = 3, l = 1/3: along x = 0 (above the core) and along a middle line of the grid: |p| : A - 1 (|zeta|); then 1-|zeta| along h = 0.
Criterion: max of r^(1/2)|A-1|, r = |K|, must not grow with T."""
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
import numpy as np
from strip_solver import Strip,flat
a,l=3.,1/3; Ns,Nt=200,50; Tm=3e5; s0=np.log(1+2*Tm/a/np.pi)+5/l; T=10*a; f=16.
while f>=1: S=Strip(a*f,l,T*f,Ns,Nt,s0=s0); (A,B)=flat(S) if f==16 else (A,B); A,B,n,ok=S.solve(A,B); f/=2

for T1 in (3e3,3e4,3e5):
    while T<T1*(1-1e-9): T=min(T*1.5,T1); S=Strip(a,l,T,Ns,Nt,s0=s0); A,B,n,ok=S.solve(A,B)
    w=S.s[:-1,None]+1j*S.th[None,:]; z=S.c*2*np.arctanh(np.exp(w)); mu=a*z.imag; h=S.h(A[:-1],B[:-1],mu); r=np.sqrt(abs(A[:-1])**2*np.exp(2*h/a)+abs(B[:-1])**2*np.exp(-2*h/a))
    K=np.sqrt(a*a+r*r); top=abs(A[:-1])*np.exp(h/a)>abs(B[:-1])*np.exp(-h/a); q=np.where(top,abs(A[:-1]-1),0)*np.sqrt(K); print('T',T,ok,'max r^(1/2)|A-1| where |V|>|W|, r>4: %.4f, r>20: %.4f'%(q[K>4].max(),q[K>20].max()))
    for j,name in ((Nt,'x=0'),(Nt//2,'mid')):
        i=np.arange(60,Ns,9); print(name,' '.join('%.3g:%.4f%+.4fi(z %.4f)'%(r[k,j],A[k,j].real-1,A[k,j].imag,abs((A*B)[k,j])) for k in i if r[k,j]>3))
    # along h=0
    j=0; print('h=0 x:',' '.join('%.3g:%.4f'%(z[k,0].real,1-abs((A*B)[k,0])) for k in np.arange(100,Ns-1,6)))
