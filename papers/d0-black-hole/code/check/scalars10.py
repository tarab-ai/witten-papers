# Context (true and complete): pure mathematics and mathematical physics.
# Scalars of order R^6 with ten antisymmetrised indices, Q^{abcd} R R with Q = delta^{(10)}_{(10)} R^4 : S1=Q^abcd R_abxy R_cdxy, S2=Q^abcd R_axcy R_bxdy, S3=Q^abcd R_axcy R_bydx.
# Added to the loop with weight |K|^-5 they vanish for at most nine curved directions. What do they do (a) to I for Schwarzschild_10, (b) to the T-duality test on Kasner?
import sys; sys.dont_write_bytecode=True; sys.path.insert(0,__file__.rsplit('/',1)[0])
import itertools
from kasner import *
from so10_ten import sets
def match(k,dirs):                   # sum over perfect matchings of prod kappa
    if not dirs: return 1.
    a=dirs[0]; return sum(k[a,b]*match(k,[x for x in dirs[1:] if x!=b]) for b in dirs[1:])
def scal(k):                         # k[a,b]=R_abab, diagonal curvature operator, 10 directions
    n=len(k); q={(a,b):match(k,[x for x in range(n) if x not in (a,b)]) for a,b in itertools.combinations(range(n),2)}
    s1=sum(v*k[a,b]**2 for (a,b),v in q.items()); s2=sum(v*sum(k[a,x]*k[b,x] for x in range(n) if x not in (a,b)) for (a,b),v in q.items()); return np.array([s1,s2,s2-s1/2])
def kas(p):
    n=len(p)+1; k=np.zeros((n,n))
    for i in range(1,n):
        k[0,i]=k[i,0]=-p[i-1]*(p[i-1]-1)
        for j in range(1,i): k[i,j]=k[j,i]=-p[i-1]*p[j-1]
    return k
k=np.zeros((10,10)); k[0,1]=k[1,0]=28
for i in range(2,10):
    k[0,i]=k[i,0]=k[1,i]=k[i,1]=-3.5
    for j in range(2,i): k[i,j]=k[j,i]=1
s=scal(k); print('Schwarzschild_10, coefficient of x^6:',s,' -> I at alpha=1:',s/27.5,' alpha=0:',s/45)
SCH=s/27.5
CASES=((2,5,.3,-.9,.9),(2,5,.1,-.9,.9),(6,1,.5,-.9,-.9),(6,1,-.1,-.9,-.9),(2,5,-.2,-.9,-.9))
if __name__=='__main__':
    for nz,mult,Qz,g1,g2 in CASES:
        Qy,Qz,Qi,u=sets(nz,mult,Qz,(g1,g2)); pM,py,p,rho,S=exponents(Qy,[Qz]+[Qi]*nz+[u]*mult); v=scal(kas([pM,py]+list(p[1:]))); w=rho**-12*mellin([1.],2.5,-20/(S+1))
        print('nz %d Qz %.1f: contributions to the T-duality value of A for coefficient (1/I of the scalar at alpha=1, i.e. change of I by 1):'%(nz,Qz),v*w/SCH)
