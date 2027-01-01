# Context (true and complete): mathematical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# Independent check of section B1: SO(5) -> U(2) branching by Weyl's character formula (alternating sum), eigenvalues, rates, one-form and function multiplicities.
from collections import Counter
from math import sqrt
from fractions import Fraction as Fr
def chi(a, b):                                        # weights of V(a,b): numerator/denominator of the Weyl formula, exact polynomial division; variables x^(1/2), y^(1/2)
    W = [(s,t,sw,(1 if sw == 0 else -1)*s*t) for s in (1,-1) for t in (1,-1) for sw in (0,1)]
    num = Counter(); l = (2*a+3, 2*b+1)
    for s,t,sw,sg in W: v = (l[1],l[0]) if sw else l; num[(s*v[0],t*v[1])] += sg
    for r in ((2,0),(0,2),(2,2),(2,-2)):              # divide by e^(r/2)-e^(-r/2), doubled exponents
        q = Counter(); num = Counter({k:v for k,v in num.items() if v})
        key = lambda w: (w[0]*r[0]+w[1]*r[1]); h = (r[0]//2, r[1]//2)
        while num:
            k = max(num, key=key); c = num.pop(k); q[(k[0]-h[0],k[1]-h[1])] += c; z = (k[0]-r[0],k[1]-r[1]); num[z] += c
            if num[z] == 0: del num[z]
        num = q
    return Counter({(k[0]//2,k[1]//2):v for k,v in num.items() if v})
def branch(W):                                        # U(2) content: SU(2) highest weight j = x-y, charge x+y
    out = Counter(); m = lambda w: W.get(w,0)
    for (x,y) in W:
        if x-y >= 0: n = m((x,y))-m((x+1,y-1)); out[(x-y,x+y)] += n
    return +out
fun = [(0,0)]; one = [(0,2),(0,-2),(1,1),(1,-1)]; p11 = [(0,0),(2,0),(1,3),(1,-3)]; om3 = None
rows = []
for a in range(5):
    for b in range(a+1):
        W = chi(a,b); B = branch(W); nu = 2*(a*(a+3)+b*(b+1)); rows.append((nu,a,b,sum(W.values()),*[sum(B[x] for x in L) for L in (fun,one,p11)]))
print("nu = 2(a(a+3)+b(b+1)) [0810.0164, eq. 33 and the line after]; multiplicities in functions, 1-forms, primitive (1,1)-forms; lambda = (-7+sqrt(1+4 nu))/2")
for r in sorted(rows)[:9]: print("   nu = %3d  V(%d,%d) dim %3d   %d / %d / %d   coclosed (1,1) at least %d   lambda = %.3f" % (*r, max(0, r[6]-(r[5]-(r[4] if r[0] else 0))), (-7+sqrt(1+4*r[0]))/2))
print("   values with 12 < nu < 20: %s" % [r[0] for r in rows if 12 < r[0] < 20])
print("V(2,0): (1,1)-part 2 = [d d^c f]_0, not coclosed since 2 nu/3 - 4 = %s, + exactly one coclosed copy of dimension 14" % (Fr(2*20,3)-4))
print("step to the power: metric change (r/L)^lambda, r ~ 1/M11, L = z^2/M11: z^(-2 lambda) = z^-2 for lambda = 1; second order z^-4")
print("one-dimensional representations at 0 < nu <= 40: none except V(0,0) -> no first-order effect on a quantity invariant under Sp(2), at any lambda > 0")
