# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes at low temperature, gravity side.
# Runs symbol.py on random light-cone jets: degrees, sizes, constraints (trace, gamma-trace) at every order in theta.
import sys,time; sys.path.insert(0,__file__.rsplit('/',1)[0])
from symbol import *; from jets import jets
for d,seed in ((4,1),(5,2)):
    t0=time.time(); R,DR,DDR,err=jets(d+1,np.random.default_rng(seed),lc=True); tot,P,F=symbol(R,DR,DDR)
    print('transverse dimension',d,' jet error %.1e'%err,' time %.0f s'%(time.time()-t0))
    print('  size of T by degree in theta:',{k:round(float(np.abs(v).max()),5) for k,v in sorted(tot.items())})
    for nm,f in P.items(): print('   ',nm,{k:round(float(np.abs(v).max()),5) for k,v in sorted(f.items())})
    tr=add((1,{k:ein('iiK->K',v) for k,v in F['H'].items()}),(-1/12,{k:ein('iiK->K',v) for k,v in F['GG'].items()})); print('  R_++ - G^2/12 :',{k:'%.1e'%np.abs(v).max() for k,v in tr.items()})
    gt=num('ixy,iy->x',g,F['psi']); print('  gamma_i psi_+i :',{k:'%.1e'%np.abs(v).max() for k,v in gt.items()},' size of psi',{k:round(float(np.abs(v).max()),3) for k,v in F['psi'].items()})
    gt=num('ixy,iy->x',g,F['ppsi']); print('  gamma_i D_+psi_+i :',{k:'%.1e'%np.abs(v).max() for k,v in gt.items()},' size',{k:round(float(np.abs(v).max()),3) for k,v in F['ppsi'].items()})
