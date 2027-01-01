# Context (true and complete): pure mathematics and mathematical physics.
# Normalisation of the 16-dimensional Grassmann integral used for L8 and L12 against the supertrace over all 11d fields: L8 = Str E^4/24 on Schwarzschild_{m+2} x flat.
import sys,io,contextlib; sys.dont_write_bytecode=True; sys.path.insert(0,__file__.rsplit('/',2)[0])
with contextlib.redirect_stdout(io.StringIO()): import gravity_a1 as g
import numpy as np
for m,known in ((7,16086.),(8,40320.)):
    R=np.zeros((11,)*4)
    def put(a,b,v): R[a,b,a,b]=R[b,a,b,a]=v; R[a,b,b,a]=R[b,a,a,b]=-v
    put(0,1,m*(m-1)/2)
    for i in range(2,m+2):
        put(0,i,-(m-1)/2);put(1,i,-(m-1)/2)
        for j in range(i+1,m+2): put(i,j,1.)
    E=g.Eop(R); q=g.Str(lambda k:np.linalg.matrix_power(E[k],4)).real; I=q/24/((m-1)*(4+(7-m)/(m-1))); print('m=%d Str E^4 = %.6f -> radial integral of Str E^4/24 = %.9g ; radial integral with superfields (operator/ten): %g'%(m,q,I,known))
