# index of the SU(2) flavour symmetry in E8, read off a 6d quiver: sum over curves a of m_a * det(eta of the curves left of a)
# Theories: arXiv:1811.04921, appendix B.5, centralizer SU(2). Compared with the indices in ../lean-e8 (Lean).
# m = coefficient of (1/4)TrF^2 of SU(2) in the Green-Schwarz term of curve a
from collections import Counter
def det(c):
    a,b=1,1           # det of empty chain ; recursion D_n=c_n D_{n-1}-D_{n-2}
    p=0; a=1
    for x in c: a,p=x*a-p,a
    return a
T=[("2(su2 su3 su2)..12",[2,2,2,2,2,1],{2:1}),
("222221 12",[2]*5+[1],{i:1 for i in range(5)}),
# 2 su2 su2 2 1: on each su2 the half-hypers are 7 of G2 = (2',2_F)+(1,3_F), so m = 1+2 = 3 on both
("2(su2 su2)2 1 11",[2,2,2,2,1],{1:3,2:3}),
("22221 11",[2]*4+[1],{i:1 for i in range(4)}),
("2221 10",[2]*3+[1],{i:1 for i in range(3)}),
("221 9",[2]*2+[1],{i:1 for i in range(2)}),
("21 8",[2,1],{0:1}),
("g2 3, so8",[3,1,4,1,3,2,2,1],{0:1}),
("su3, f4 on 4",[3,1,4,1,3,2,2,1],{2:3}),
("so8, g2 on 3",[4,1,3,1,5,1,3,2,2,1],{2:1}),
("f4 on 4, su3",[4,1,3,1,5,1,3,2,2,1],{0:3}),
("g2 su2 [1] f4",[3,2,1,5,1,3,2,2,1],{2:3}),
("f4 [1] su2 g2",[5,1,2,3,1,5,1,3,2,2,1],{1:3}),
("NEW 2(su2^3)2 1",[2,2,2,2,2,1],{1:3,2:2,3:3}),   # middle su2: two bifundamentals, m=1+1
("NEW su2g2 1 g2su2",[2,3,1,3,2,2,1],{2:8}),       # E-string: G2 x G2 x SU(2) in E8, SU(2) of index 8
("e7 on 5 (SO(3))",[5,1,2,3,1,5,1,3,2,2,1],{0:24})]
ph=Counter()
for n,c,m in T:
    k=sum(v*det(c[:a]) for a,v in m.items()); ph[k]+=1
    # endpoint: with the e8 curve, chain left of it must have det 1 after blow-downs
    print(f'{n:22s} level {k:3d}   det(chain)={det(c)}')
M=Counter({1:2,3:4,24:2,6:2,15:4,40:1,10:1})
print('theories',sorted(ph.elements())); print('Lean   ',sorted(M.elements())); print('Lean minus theories',sorted((M-ph).elements()),' theories minus Lean',sorted((ph-M).elements()))
