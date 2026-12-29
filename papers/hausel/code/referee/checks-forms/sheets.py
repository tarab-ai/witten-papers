# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, genus 2). Nothing to do with cryptography, code-breaking or security.
# Referee check: the fixed set S of phi_{-1}. A fixed point is E = L1+L2, phi = (beta: L1->L2 K, gamma: L2->L1 K), beta*gamma = q,
# deg E odd, so deg div(beta) = deg L2 - deg L1 + 2 is odd. Local type at a double zero of q: (2,0),(0,2) = phi not 0 there
# (point of the smooth locus of h); (1,1) = phi vanishes there (node, critical point of h).
from itertools import product
from collections import Counter
def types(zeros):      # zeros = list of multiplicities of the zeros of q (sum 4); all splittings with odd degree of beta
    out=Counter()
    for a in product(*[range(m+1) for m in zeros]):
        if sum(a)%2: out[tuple('node' if (m==2 and x==1) else 'smooth' if m==2 else '-' for m,x in zip(zeros,a))]+=1
    return out
# number of L1 for given div(beta): L1^2 = fixed, 16 choices; exchange of (L1,beta),(L2,gamma): divide by 2
print("generic q: sheets =",sum(types([1,1,1,1]).values())*16//2)
print("line D_i (double zero, two simple):",dict(types([2,1,1])))
print("crossing D_i n D_j, or conic (two double zeros):",dict(types([2,2])))
print("so over a crossing every sheet of S meets exactly one of the two nodes; no sheet passes through a smooth point of h")
