# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.
# Test of the list of summands of Rh_* on B-0 (forms.md section 6): B (IC of Lambda^i R^1), Q_K = {omega^2, omega in H^0(K)},
# Q_L = {omega^2, omega in H^0(K L)}, L^2 = O, L not O (2^(2g)-1 of them).
# A. local, at quadratic differentials with p double zeros: fibre E-polynomial against the stalks of IC(Lambda^i) (Cattani-Kaplan-Schmid complex).
# B. global: H^*(M) with perversities (formula of Hausel-Rodriguez-Villegas; P=W) minus Q_K, Q_L must be stalks at 0 of IC_B(Lambda^i).
import itertools, sys
import numpy as np, sympy as sp
from math import comb
print("Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.")
P=1000003
def rank(M):
    M=np.array(M,dtype=np.int64)%P; r=0
    if M.size==0: return 0
    for c in range(M.shape[1]):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        k=r+nz[0]; M[[r,k]]=M[[k,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,P)%P
        o=np.nonzero(M[:,c])[0]; o=o[o!=r]; M[o]=(M[o]-np.outer(M[o,c],M[r]))%P
        r+=1
        if r==M.shape[0]: break
    return r
def cks(cs,d):
    """reduced part: H^1 = W + W^*, W=<c's>, dim d; stalk cohomology of IC(Lambda^i) by weight: {(i,m): {w: dim}}"""
    n=2*d; p=len(cs); N1=[]
    for c in cs:                       # N(f_j)=c_j*c, basis e_1..e_d (weight 0), f_1..f_d (weight 1)
        A=np.zeros((n,n),int)
        for j in range(d):
            for i in range(d): A[i,d+j]=c[i]*c[j]
        N1.append(A)
    res={}
    for i in range(n+1):
        S=list(itertools.combinations(range(n),i)); ix={s:k for k,s in enumerate(S)}
        wt=np.array([sum(x>=d for x in s) for s in S])
        NL=[]
        for A in N1:
            B=np.zeros((len(S),len(S)),int)
            for k,s in enumerate(S):
                for a,x in enumerate(s):
                    for y in np.nonzero(A[:,x])[0]:
                        if y in s and y!=x: continue
                        t=list(s); t[a]=int(y); sg=1
                        u=sorted(t); perm=[u.index(z) for z in t]
                        sg=(-1)**sum(perm[a1]>perm[b1] for a1 in range(i) for b1 in range(a1+1,i))
                        B[ix[tuple(u)],k]+=sg*A[y,x]
            NL.append(B)
        prod={():np.eye(len(S),dtype=int)}
        for m in range(1,p+1):
            for I in itertools.combinations(range(p),m): prod[I]=(NL[I[0]]@prod[I[1:]])%P
        for w in range(0,d+p+1):       # weight in L(-m): the element N_I v has the weight of v
            src=np.nonzero(wt==w)[0]
            dims=[]; rk=[0]
            for m in range(p+1):
                Is=list(itertools.combinations(range(p),m)); dims.append(sum(rank(prod[I][:,src]) for I in Is))
                if m<p:                # d: N_I v -> sum +- N_k N_I v ; rank of the block map restricted to images
                    Js=list(itertools.combinations(range(p),m+1)); rows=[]
                    # generators of the source: (I, v); map to (J); relations are automatic because N_J v depends on N_I v only
                    M=np.zeros((len(Js)*len(S),len(Is)*len(src)),int)
                    for a,I in enumerate(Is):
                        for k in range(p):
                            if k in I: continue
                            J=tuple(sorted(I+(k,))); sg=(-1)**J.index(k)
                            M[Js.index(J)*len(S):(Js.index(J)+1)*len(S), a*len(src):(a+1)*len(src)]=sg*prod[J][:,src]
                    rk.append(rank(M))
                else: rk.append(0)
            for m in range(p+1):
                h=dims[m]-rk[m]-rk[m+1]
                if h: res.setdefault((i,m),{})[w]=h
    return res
q=sp.symbols('q')
def test(name,cs,d,V):
    r=cks(cs,d); E=sum((-1)**(i+m)*h*q**w for (i,m),D in r.items() for w,h in D.items())
    pure=all(2*w<=i+m for (i,m),D in r.items() for w in D)
    top={(i,m):D for (i,m),D in r.items() if m>=d}
    high={m:sum(sum(D.values()) for (i,mm),D in r.items() if mm==m) for m in range(len(cs)+1)}
    print(f"  {name}: delta={d}, p={len(cs)}; fibre E-polynomial {sp.expand(V*q**d)}; IC stalks {sp.expand(E)}; difference {sp.expand(V*q**d-E)}")
    print(f"     total ranks of H^m(IC(Lambda^*)): {high}; part with m >= delta: {top}; weights <= degree: {pure}")
    return sp.expand(V*q**d-E)
print("A. local test (E-polynomial of the fibre without the abelian factor; fibre = V*q^delta, V = number of vertices of the periodic arrangement)")
I=lambda n:[[int(i==j) for j in range(n)] for i in range(n)]
for p in (1,2,3): test(f"{p} double zeros, other zeros simple",I(p),p,1)
for g in (2,3):
    p=2*g-2
    test(f"genus {g}, all zeros double, L not trivial (Q_L)",I(p),p,2)
    test(f"genus {g}, all zeros double, L trivial (Q_K)",I(p-1)+[[-1]*(p-1)],p-1,p)
print("   (Q_K: B is the hyperplane {sum of residues = 0} in the versal base C^p; the class with m = delta = p-1 is not in the IC of B: it is the summand on Q_K.)")
print("B. global test")
Q,t=sp.symbols('Q t')
def inv(g):
    f=(Q**2*t**3+1)**(2*g)/((Q**2*t**2-1)*(Q**2*t**4-1))+Q**(2*g-2)*t**(4*g-4)*(Q**2*t+1)**(2*g)/((Q**2-1)*(Q**2*t**2-1)) \
     -sp.Rational(1,2)*Q**(2*g-2)*t**(4*g-4)*(Q*t+1)**(2*g)/((Q*t**2-1)*(Q-1))-sp.Rational(1,2)*Q**(2*g-2)*t**(4*g-4)*(Q*t-1)**(2*g)/((Q+1)*(Q*t**2+1))
    return {k:int(c) for k,c in sp.Poly(sp.cancel(sp.together(f)),Q,t).terms()}
def ok(R,N):
    bad=[]
    for (l,k),c in R.items():
        m=k-l
        if c<0: bad.append(("negative",l,m,c))
        if c and not 0<=m<=N-1: bad.append(("stalk condition m<=N-1",l,m,c))
        if c and R.get((2*N-l,2*N-l+m),0)!=c: bad.append(("symmetry i<->2N-i",l,m,c,R.get((2*N-l,2*N-l+m),0)))
        if l+2<=N and R.get((l+2,l+2+m),0)<c: bad.append(("Lefschetz i->i+2",l,m,c))
    return bad
for g in (2,3,4,5):
    N=3*g-3; H=inv(g); d=2*g-3
    for par in (None,0,1):
        R=dict(H)
        if par is not None:
            for j in range(2*g+1):
                if j%2==par: key=(d+j,2*d+j); R[key]=R.get(key,0)-comb(2*g,j)
        b=ok(R,N); print(f"  g={g}, invariant part, Q_K with",{None:'nothing',0:'Lambda^j H^1(C), j even',1:'Lambda^j H^1(C), j odd'}[par],": conditions for IC_B(Lambda^i)",("all hold" if not b else f"FAIL ({len(b)}), first {b[0]}"))
        if not b:
            A={}
            for (l,k),c in R.items():
                if c: A.setdefault(l,{})[k-l]=c
            if g<=3: print("     stalks at 0 of IC_B(Lambda^i), {i: {m: dim}} =",dict(sorted(A.items())))
    dl=2*g-2; mine=sorted((2*dl+j,comb(2*g-2,j)) for j in range(2*g-1) if j%2==1)
    hit=sorted((2*(g+2*e-2)+2*g-2*e-1,comb(2*g-2,2*g-2*e-1)) for e in range(1,g))
    print(f"  g={g}, each L: Q_L gives (degree, dim) {mine}; Hitchin's fixed point formula {hit}; equal: {mine==hit}")
    mm=max(k-l for (l,k),c in H.items() if c)
    print(f"  g={g}, a summand at 0 would give classes with (i,m) = (N,N) = ({N},{N}); largest m in H^*(M) is {mm}; summand at 0 is zero: {mm<N}")
print("  Reading: j even is excluded. 'Nothing on Q_K' is NOT excluded by the global conditions; that the summand on Q_K is there, of rank 1, is seen in part A only.")
