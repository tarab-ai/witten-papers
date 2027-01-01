# Context (true and complete): pure mathematics and mathematical physics.
# Sharp version of alpha_fit2.py on the stored densities: error of each radial integral = spread over the three highest degrees of the radial fit + 2e-9 relative.
# For each number of coefficients: chi^2/dof and alpha=1, for t-Z(v) and for the control t alone. Arguments: m
import sys,os; sys.path.insert(0,__file__.rsplit('/',1)[0]); import alpha_fit2 as F; import numpy as np
m=F.m; n=F.n; rng=np.random.default_rng(6); AL=F.AL
for tag in ('','_t'):
    fn='%s/mom/alpha2_m%d_n%d%s.npz'%(F.HERE,m,n,tag)
    if not os.path.exists(fn): continue
    V=np.load(fn)['V']; print('m=%d insertion %s'%(m,'t alone (control)' if tag else 't-Z(v)'))
    for c,which,sets in ((0,8,((4,0),(5,0),(6,0))),(1,12,((3,0),(4,0),(5,0),(6,0),(7,0),(5,1),(6,1)))):
        I=[];er=[]
        for i,al in enumerate(AL):
            r=np.array([F.rint(V[i,:,c],al,which,d,lo) for d in range(n-3,n) for lo in ((2,3,4) if al==1 else (4,))]); I.append(np.median(r)); er.append(np.ptp(r)+2e-9*abs(np.median(r)))
        I=np.array(I);er=np.array(er); print('  L%d alpha=1 direct: %.9g +- %.1g ; relative errors for alpha<=.81: %.0e..%.0e'%(which,I[-1],er[-1],(er/abs(I))[AL<=.81].min(),(er/abs(I))[AL<=.81].max()))
        for J,d in sets:
            L=[(j,l) for l in (range(3) if which==12 else (0,)) for j in range(J+l*d)]
            for direct in (1,0):
                u=AL<1 if not direct else AL<2; w=1/er[u]; A=np.array([F.basis(al,which,L) for al in AL[u]]); cs=np.linalg.norm(A*w[:,None],axis=0); U,sv,Vt=np.linalg.svd(A*w[:,None]/cs,full_matrices=False); k=sv>1e-12*sv[0]; f=lambda I_:(Vt[k].T@((U[:,k].T@(I_*w))/sv[k]))/cs
                x=f(I[u]); chi=(A@x-I[u])*w; dof=u.sum()-k.sum(); b=F.basis(1.,which,L); mc=np.std([b@f(I[u]+er[u]*rng.normal(size=u.sum())) for _ in range(300)])
                print('    L%d j<=%d%s: %d coefficients, rank %d, chi^2/dof %.3g, largest deviation %.3g errors, alpha=1 %s: %.9g +- %.1g'%(which,J-1,'+l' if d else '',len(L),k.sum(),chi@chi/dof,abs(chi).max(),'fitted  ' if direct else 'predicted',b@x,mc),flush=True)
