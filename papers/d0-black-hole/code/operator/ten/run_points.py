# Context (true and complete): pure mathematics and mathematical physics.
# Moments at further radial points. Arguments: m, x1, x2, ...
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from l12 import *
for x in sys.argv[2:]: compute(float(x),int(sys.argv[1]))
