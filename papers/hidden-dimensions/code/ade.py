"""Mathematics (spectral geometry).
Density form: at a point p where M looks like R^(n-4) x C^2/Gamma, theta_p = 1/|Gamma|: sqrt(lambda_1) V^(1/n) <= B_n |Gamma|^(-1/n)."""
import math, itertools, numpy as np
B7, E7 = 8.72350, 8.45653
print("limits in dimension 7 by gauge group of the ADE singularity (E7 torus: 8.4565)")
for g, o in (("SU(2)",2),("SU(3)",3),("SU(5)",5),("SO(10): D5",12),("E6",24),("E7",48),("E8",120)): print(f"  {g:11s} |Gamma|={o:3d}  {B7*o**(-1/7):.3f}")
print("exact test, T^4/Z_2 (n=4, 16 points with |Gamma|=2): limit %.4f" % (7.6544*2**-.25))
D4 = np.array([[1,-1,0,0],[0,1,-1,0],[0,0,1,-1],[0,0,1,1.]])   # dual lattice D4: cos(2 pi k x) survives, volume halves
q = min(np.sum((np.array(c)@D4)**2) for c in itertools.product(range(-2,3),repeat=4) if any(c)); V = 1/abs(np.linalg.det(D4))/2
print("  value for the D4 torus: %.4f" % (2*math.pi*q**.5*V**.25))
print("Poincare sphere S^3/I*: lambda_1=168, m = %.4f; densest flat 3-torus 7.0526" % (168**.5*(2*math.pi**2/120)**(1/3)))
