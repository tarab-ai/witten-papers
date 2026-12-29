# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). Nothing to do with cryptography, code-breaking or security.
# Referee check: intersection form on H_c^{2N}(M) for the sphere with n points (n=4,5,6,7), by localization for the C^*-action.
# Chamber without stable bundles: the fixed components are F = P^m, one for every pair (d,J) with d+sum_J a - sum_{J^c} a > 0,
#   E = L+L', deg L = d, deg L' = -d, flag = L exactly on J, m = -2d-2+n-|J| >= 0 zeros of phi: L -> L'K(D-J).
# y = c_1(L'L^{-1}) = H-u on F. Tangent space: T'+u T'^*, T' = -1+(N-m)e^{H-u}+(m+1)e^{u-H}; so
#   e(normal) = (H-u)^{N-m}(2u-H)^{N-m}(u-H)^{m+1}/u.
# H_T^*(M): generated over Q[u] by f_i = c_1(E_i/F_i)-c_1(F_i) = -y on ... (sign eps_i) and a2 = (deg L'-deg L) y (slant products).
# Then H_c^{2N}(M) = {alpha in sum_F (H^*(F)[u,1/u])_{deg 2N} : int alpha beta = 0 for all beta in H_T^{<2N}} and the form is int alpha alpha'.
# Exact arithmetic (Fractions, rank and signature by exact LDL^T modulo the kernel).
import itertools, random, sys
from fractions import Fraction as Q
from math import comb
random.seed(11)
def comps(n,a):
    out=[]
    for k in range(n+1):
        for J in itertools.combinations(range(n),k):
            for d in range(-n,n+1):
                m=-2*d-2+n-k
                if m>=0 and d+sum(a[i] if i in J else -a[i] for i in range(n))/1>0: out.append((d,frozenset(J),m))
    return out
def mul(p,q,m):
    r=[Q(0)]*(m+1)
    for i,x in enumerate(p):
        if x:
            for j,z in enumerate(q):
                if i+j<=m and z: r[i+j]+=x*z
    return r
def inv(p,m):
    r=[Q(0)]*(m+1); r[0]=1/Q(p[0])
    for i in range(1,m+1): r[i]=-r[0]*sum((p[j] if j<len(p) else 0)*r[i-j] for j in range(1,i+1))
    return r
def powr(p,k,m):
    r=[Q(1)]+[Q(0)]*m
    for _ in range(k): r=mul(r,p,m)
    return r
def rref(rows):
    rows=[r[:] for r in rows]; piv=[]; r=0
    if not rows: return [],[]
    for c in range(len(rows[0])):
        p=next((i for i in range(r,len(rows)) if rows[i][c]!=0),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]; iv=1/rows[r][c]; rows[r]=[x*iv for x in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][c]!=0:
                f=rows[i][c]; rows[i]=[x-f*z for x,z in zip(rows[i],rows[r])]
        piv.append(c); r+=1
        if r==len(rows): break
    return rows[:r],piv
def signature(M):
    M=[r[:] for r in M]; n=len(M); pos=neg=0; act=list(range(n))
    while act:
        p=next((i for i in act if M[i][i]!=0),None)
        if p is None:
            pr=next(((i,j) for i in act for j in act if M[i][j]!=0),None)
            if pr is None: break
            i,j=pr
            for k in range(n): M[i][k]+=M[j][k]
            for k in range(n): M[k][i]+=M[k][j]
            continue
        if M[p][p]>0: pos+=1
        else: neg+=1
        act.remove(p)
        for i in act:
            f=M[i][p]/M[p][p]
            if f:
                for k in range(n): M[i][k]-=f*M[p][k]
                for k in range(n): M[k][i]-=f*M[k][p]
    return pos,neg,len(act)
for n in [int(x) for x in sys.argv[1:]] or [4,5,6]:
    N=n-3
    while True:                         # weights 0<a_i<1/2 (pardeg L = d+sum_J a - sum_{J^c} a), generic, no stable bundle
        a=[Q(random.randrange(1,40),1000) for _ in range(n)]; a[0]=Q(random.randrange(300,480),1000)
        F=comps(n,a); b=[0]*(N+1)
        for d,J,m in F:
            if m>N: break
            for j in range(m+1): b[N-m+j]+=1
        else:
            if b[0]==1: break
    # vector of length sum(m+1): coefficient of H^j (u-power fixed by the degree)
    dim=sum(m+1 for _,_,m in F)
    def ev(poly):   # poly: list of per-component polynomials in H at u=1
        return [c for p in poly for c in p]
    y=[[Q(-1)]+([Q(1)] if m else [])+[Q(0)]*(m-1) for _,_,m in F]
    gens=[]
    for i in range(n): gens.append([[(1 if i in J else -1)*c for c in y[k]] for k,(d,J,m) in enumerate(F)])
    gens.append([[(-2*d)*c for c in y[k]] for k,(d,J,m) in enumerate(F)])
    gens.append([[Q(1)]+[Q(0)]*m for d,J,m in F])     # u = 1: homogeneous, so degree k part = polynomials of degree <= k at u=1
    levels=[[ [[Q(1)]+[Q(0)]*m for d,J,m in F] ]]; ranks=[1]; basis=[ev(levels[0][0])]
    cur=levels[0]
    for k in range(1,N+1):
        new=[]
        for p in cur:
            for g in gens: new.append([mul(p[t],g[t],F[t][2]) for t in range(len(F))])
        R,_=rref([ev(p) for p in new]); ranks.append(len(R))
        cur=[]
        for r in R:
            q=[];s=0
            for _,_,m in F: q.append(r[s:s+m+1]); s+=m+1
            cur.append(q)
        levels.append(cur)
    betti=[ranks[0]]+[ranks[k]-ranks[k-1] for k in range(1,N+1)]
    # integration functional
    ie=[]
    for d,J,m in F:
        den=mul(mul(powr([Q(-1),Q(1)],N-m,m),powr([Q(2),Q(-1)],N-m,m),m),powr([Q(1),Q(-1)],m+1,m),m); ie.append(inv(den,m))
    def pair(p,q): return sum(mul(mul(p[t],q[t],F[t][2]),ie[t],F[t][2])[F[t][2]] for t in range(len(F)))
    unit=[]
    for t,(d,J,m) in enumerate(F):
        for j in range(m+1):
            e=[[Q(0)]*(mm+1) for _,_,mm in F]; e[t][j]=Q(1); unit.append(e)
    # sanity: lower integrals vanish (int of classes of degree < 2N ... must be polynomial in u, so 0 below top degree)  is NOT required for noncompact M
    A=[[pair(e,p) for e in unit] for p in levels[N-1]]
    R,piv=rref(A); free=[c for c in range(dim) if c not in piv]
    ker=[]
    for f in free:
        v=[Q(0)]*dim; v[f]=Q(1)
        for i,c in enumerate(piv): v[c]=-R[i][f]
        ker.append(v)
    def split(v):
        q=[];s=0
        for _,_,m in F: q.append(v[s:s+m+1]); s+=m+1
        return q
    K=[split(v) for v in ker]
    G=[[pair(x,z) for z in K] for x in K]
    pos,neg,nul=signature(G)
    print(f"n={n}: components {len(F)}, sum of Betti numbers {dim}; Betti numbers from the fixed points {b}, from the ring generated by tautological classes {betti};",
          f"dim H_c^{2*N} = {len(K)}; intersection form: +{pos} -{neg} 0:{nul}; rank {pos+neg}; 2^(n-1)-n = {2**(n-1)-n}",flush=True)
