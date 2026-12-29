# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""Explicit data for the middle range (proof2.md, Section 3).  FLOATING POINT CONSTRUCTION; the result is only a choice, stored as exact doubles:
at the nodes t of the elements of ../local-model/solution_K18.npz (piecewise cubic in t) the Fourier coefficients of
  F = e^{-t} x position, the frame N = (N_1..N_4) (transported normal frame, truncated at |k| <= KN and symmetrised).
usage: python mid_data.py KN nq"""
import sys; KN=int(sys.argv[1]); NQ=int(sys.argv[2]); sys.argv=['x','none']; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
from fibre import *
SCR=__import__('os').environ.get('JSCR',str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/')
def fourier(f,nq,M):                                      # values (nq^2,...) -> coefficients (...,2M+1,2M+1)
    h=np.fft.fft2(f.reshape((nq,nq)+f.shape[1:]),axes=(0,1))/nq**2; r=np.arange(-M,M+1)%nq; h=h[np.ix_(r,r)]; return np.moveaxis(h,(0,1),(-2,-1))
if __name__=='__main__':
    M=int(np.ceil(1.1548*max(KS,KN))); r=np.arange(-M,M+1); m,n=np.meshgrid(r,r,indexing='ij'); Nk=m*m-m*n+n*n
    f=Fib(4,NQ); T=[ed[0]]
    for k in range(ne): T+=list(ed[k]+(ed[k+1]-ed[k])*xi[1:])
    C={}
    g=f.g; idx=lambda i,j:(i%NQ)*NQ+j%NQ; I=np.arange(NQ*NQ); i,j=I//NQ,I%NQ
    def lin(fn):
        A=np.zeros((7,7))
        for k in range(7): x=np.eye(7)[k]; t,h=fn(x[0:6:2]+1j*x[1:6:2],x[6]); A[:,k]=[t[0].real,t[0].imag,t[1].real,t[1].imag,t[2].real,t[2].imag,h]
        return A
    c3,s3_=-.5,np.sqrt(.75); Rm=lin(lambda t,h:(t[[1,2,0]],h)); G=[]
    gens=[(Rm,lambda i,j:(j,-i-j)),(lin(lambda t,h:(om3*t,h)),lambda i,j:(i+NQ//3,j+NQ//3)),(lin(lambda t,h:(t[[1,0,2]],-h)),lambda i,j:(j,i)),(lin(lambda t,h:(np.conj(t),-h)),lambda i,j:(-i,-j))]
    F0=f.fr; Cg=[]
    for A,p in gens: q=idx(*p(i,j)); C0=np.einsum('nki,kl,nlj->nij',F0[q],A,F0).mean(0); C0=np.where(abs(abs(C0)-s3_)<1e-3,np.sign(C0)*s3_,np.round(C0*2)/2); Cg.append(C0)
    print('constant matrices',[np.round(x,3).tolist() for x in Cg])
    FN=np.zeros((len(T),7,2*M+1,2*M+1),complex); NN=np.zeros((len(T),7,4,2*M+1,2*M+1),complex)
    for k,t in enumerate(T):
        f.move(t); y,_=coef(t); FN[k]=fourier(g.B0@y,NQ,M)*(Nk<=KS*KS); fr=f.fr
        for A,p in gens:                                  # average over the group: N(g th) = A N(th) C^-1
            q=idx(*p(i,j)); C0=Cg[[x[0] is A for x in gens].index(True)]; o=3 if A is gens[0][0] or A is gens[1][0] else 2
            tot=0; Ap=np.eye(7); Cp=np.eye(4); ip=I
            for _ in range(o): tot=tot+np.einsum('kl,nkj,jm->nlm',Ap,fr[ip],Cp); ip=q[ip]; Ap=A@Ap; Cp=C0@Cp
            fr=tot/o
        NN[k]=fourier(fr,NQ,M)*(Nk<=KN*KN)
        if k%30==0: print('%.3f'%t,'change by symmetrisation %.1e'%abs(fr-f.fr).max(),' truncated part %.1e'%abs(fourier(fr,NQ,M)*(Nk>KN*KN)).sum((-1,-2)).max(),flush=True)
    np.savez(SCR+(sys_out if (sys_out:=os.environ.get('OUT')) else 'mid_data.npz'),T=np.array(T),ed=ed,xi=xi,F=FN,N=NN,KN=KN,KS=KS,C=np.array(Cg))
