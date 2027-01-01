# Context (true and complete): pure mathematics and mathematical physics.
# Checks: (1) n Om_m^(n) = e_m^c rho_c(Theta) + S(Theta,E_m) against Om from the torsion equation; (2) superdeterminant.
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from fields2 import *
m=int(sys.argv[1]); N=int(sys.argv[2]); Ni,c,inf=background(.4,m,11); f=Flow(Ni,c,N=N,k2=-1.,verbose=False); F=Fields(f); t=time.time()
r=F.rho(F.Th); a=prod(F.e,r,tr_('mc,cab->mab'),N); b=F.Sb(F.Th,F.E,'','m'); x=lin((1,a),(1,b))
for n in range(2,N+1,2): print('degree %d: |Om| %.3g, n Om - flow: %.1e'%(n,mx({n:F.Om[n]}) if n in F.Om else 0,mx(lin((n,{n:F.Om[n]} if n in F.Om else {}),(-1,{n:x[n]} if n in x else {})))))
W=sdet10(F); print('sdet by degree:',{d:float('%.4g'%mx({d:a})) for d,a in W.items()},' entries',{d:len(a.mono) for d,a in W.items()},' %.0f s'%(time.time()-t))
