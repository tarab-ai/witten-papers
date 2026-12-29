"""Subject: 6d and 3d gauge theories (mathematical physics); nothing here concerns cryptography.
Flavour symmetry computed directly, for every theory `chain of -2 curves, 1, e8`.
[E8] 1 2 2 ... with ranks 1,2,..,k,..,k,.. closed by a nilpotent orbit rho of SU(k) has the 3d mirror (1707.04370, 4.2, 5.1):
   T_rho tail - U(k) - U(N) - U(2N) - ... affine E8 with ranks N*d,   N = number of tensors,  overall U(1) removed.
Its Coulomb-branch symmetry = operators of dimension 1 = (number of nodes - 1) + monopole charges m with Delta(m)=1.
|a-b| = sum over thresholds, so Delta(m) = sum_x D(k_x), k_x(v) = number of entries of m_v above x (nested, 0<=k<=ranks), with
   D(k) = k.C.k/2 + b.k/2,  C = 2 - adjacency, b = excess of flavours.  If D >= 1 for every nontrivial k, charges with Delta=1 are single k.
On the affine part k = n*delta + lam, lam in the E8 lattice, k.C.k = lam^2.
Neutral charges (k proportional to the ranks, or a pair adding up to the ranks) commute with the topological torus: each adds 1 to the rank.
k = 1 (only empty curves): two k with D = 1/2 (opposite charges) are a free hypermultiplet, the centre of mass. Its bilinears form an sp(1)
that belongs to the free field; nested pairs of D = 1/2 are counted as well and this sp(1) is subtracted (rank 1, dimension 3)."""
import sys,pathlib,itertools
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'all-rows'))
from fractions import Fraction as Q
import numpy as np
from homs import coef,highest
I=np.eye(8,dtype=int); hr,marks=highest([I[i] for i in range(8)]); marks=np.array(marks)
def partitions(k,m):
    if k==0: yield (); return
    for a in range(min(k,m),0,-1):
        for r in partitions(k-a,a): yield (a,)+r
def chain(N,k,rho):
    """su ranks on the N-1 curves -2, counted from the -1 curve"""
    return [min(j,k)-sum(max(0,p-(N-j)) for p in rho) for j in range(1,N)]
def symmetry(N,k,rho):
    tail=[sum(rho[i:]) for i in range(1,len(rho))][::-1]      # T_rho: ranks k-rho1, k-rho1-rho2, ... (rho decreasing), nearest to U(k) last
    R=tail+[k]; t=len(R)
    bt=[(R[i-1] if i else 0)+(R[i+1] if i+1<t else N)-2*R[i] for i in range(t)]; b0=k+2*N-2*N
    count=0; low=[]; neutral=0
    for a in itertools.product(*[range(x+1) for x in R]):
        q=sum(x*x for x in a)-sum(a[i]*a[i+1] for i in range(t-1))+Q(sum(x*y for x,y in zip(a,bt)),2)
        for n in range(N+1):
            rest=q-a[-1]*n+Q(b0*n,2)
            for l2,vec in ((0,[np.zeros(8,int)]),(1,coef)):
                D=rest+l2
                if D>1: continue
                for lam in vec:
                    x=n*marks+lam
                    if (x<0).any() or (x>N*marks).any(): continue
                    if (not any(a) and n==0 and not x.any()) or (list(a)==R and n==N and (x==N*marks).all()): continue
                    if D<1: low.append((D,np.array(list(a)+[n]+list(x))))
                    else:
                        count+=1
                        full=list(a)+[n]+list(x); rk=R+[N]+list(N*marks)
                        neutral+=all(full[i]*rk[0]==full[0]*rk[i] for i in range(len(rk)))
            assert rest>-1,'longer lattice vectors needed'
    nodes=t+9
    free=0
    if low:
        rk=np.array(R+[N]+list(N*marks)); assert len(low)==2 and all(D==Q(1,2) for D,_ in low) and (low[0][1]+low[1][1]==rk).all()
        for i in range(2):
            for j in range(i,2):
                p,q=low[i][1],low[j][1]
                if (p>=q).all() or (q>=p).all(): count+=1; neutral+=(p+q==rk).all()
        free=1
    return nodes-1-8+int(neutral)-free, nodes-1+count-248-3*free, free, R     # rank and dimension beyond E8
DIM={'SU(2)':(1,3),'SU(3)':(2,8),'SU(4)':(3,15),'SU(5)':(4,24),'SU(6)':(5,35),'Sp(2)':(2,10),'G2':(2,14),'U(1)':(1,1),'∅':(0,0)}
if __name__=='__main__':
    from levels import load,build,tn
    pub={}
    for i,t in enumerate(load()):
        nd,ed,e=build(t)
        if len(nd)!=e+1 or nd[e-1][0]!=1 or any(c!=2 for c,_ in nd[:e-1]) or any(a and a[:2]!='su' for _,a in nd[:e-1]): continue
        pub[tuple(1 if a is None else int(a[2:]) for _,a in nd[:e-1][::-1])]=(i,tn(t))
    res={}
    for N in range(2,7):
        for k in range(1,7):
            for rho in partitions(k,N):
                c=tuple(chain(N,k,rho))
                if k+rho[0]<=N and c in pub: res.setdefault(c,[]).append(symmetry(N,k,rho))
    good=0
    for c in sorted(res,key=lambda c:pub[c][0]):
        i,row=pub[c]; want=tuple(sum(DIM[x][j] for x in row.split('×')) for j in(0,1)); got={x[:2] for x in res[c]}; ok=got=={want}; good+=ok
        print(f"#{i:3d} su ranks from the -1 curve {str(c):16s} mirror {'-'.join(map(str,res[c][0][3]))}-{len(c)+1}-{2*len(c)+2}..{' + free hyper' if res[c][0][2] else '':14s} computed (rank,dim) {sorted(got)}  published {row} {want}  {'agree' if ok else '<<< DIFFERENT'}")
    print('agree',good,'of',len(pub),' not covered:',[v for k,v in pub.items() if k not in res])
