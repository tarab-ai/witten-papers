# Context (true and complete): pure mathematics, topology of moduli spaces of Higgs bundles (Hausel's conjecture, even degree), second reading of analysis-2.md. Nothing to do with cryptography, code-breaking or security.
r"""Second reader's tests for analysis-2.md, Sections 2 to 5.
(A) dimensions and degrees, genus 2 to 40: Lemma 2.1 (h^1 of the deformation complex from its Euler number, with h^0 = h^2 = 1), Lemma 2.2, Lemma 3.1 (b), Lemma 3.4, Section 9 no. 1, Proposition 5.1.
(B) formula (4.1) for every pattern of zeros of omega, by COUNTING over F_q: the group (prod_p (F_q[z]/z^(a_p))^*)/F_q^* is enumerated (no formula for its order is used), the bidegrees are enumerated from the
    stability condition; the numbers are divided by #Jac(C)(F_q).  It tests W(even;IC) = W(odd) - L^(m-1) and the numbers of strata of top dimension."""
import sys
from itertools import product
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '../../../../lib'))
from wlab import cases
from sympy.utilities.iterables import partitions

def dims(g):
    N=3*g-3; n1=2*g-2; T=3*g-3
    chi=(3*(1-g)+3*(1-g))-3*(g-1)           # chi(A_0) - chi(End_0 E x K)
    h1=1+1-chi; V0=T+2*g; Z=2*n1-2
    t=[h1==V0+2*n1, V0+Z==3*T, h1-2==3*T]   # tangent space; local dimension of curly M; minus one equation, minus C^*
    lo,hi=0,2*(n1-2); ilo,ihi=2*Z-hi,2*Z-lo # degrees of i^*IC and i^!IC
    t+=[hi==4*g-8, ilo==4*g-4, ihi==8*g-12, ilo-2>hi]          # the last one: Hom(i^*IC, i^!IC[2]) = 0
    h1Q=(4*g-4)+0+1                          # [T -> K]: h^0 = 0, h^2 = 1
    t+=[h1Q==T+g, 2*N-(n1-1)==h1Q]           # = dim{(C',omega')}; ker l_Z has codimension deg Z - 1 = n' - 1 in T curly B
    dO=2*g-3; dL=2*g-2
    t+=[g+Z==N+dO, N-dO==g, N-dL==g-1, 2*g+hi<2*N, 2*dL>2, g<N]
    return all(t)

def units(a,q):                              # number of units of F_q[z]/z^a, by enumeration (a unit: there is an inverse)
    if a==0: return 1
    els=list(product(range(q),repeat=a)); one=(1,)+(0,)*(a-1); num=0
    for u in els:
        # inverse by solving coefficient by coefficient; exists or not
        v=[]; ok=True
        for k in range(a):
            s=sum(u[i]*v[k-i] for i in range(1,k+1))%q
            c=[x for x in range(q) if (u[0]*x+s-one[k])%q==0]
            if len(c)!=1: ok=False; break
            v.append(c[0])
        num+=ok
    return num

def pattern(g,part,q):
    m=2*g-2; U={a:units(a,q) for a in range(0,max(part)+1)}
    odd=ev=0; topo=tope=0
    for a in product(*[range(0,k+1) for k in part]):          # a_p = m_p - D_p
        e=sum(a)
        if e==0: continue
        size=1
        for x in a: size*=U[x]
        assert size%(q-1)==0
        size//=q-1
        no=sum(1 for l in range(-3*m,3*m) if 2*l<1 and 2*(1-e-l)<1)      # d = 1
        ne=sum(1 for l in range(-3*m,3*m) if 2*l<0 and 2*(-e-l)<0)       # d = 0, stable
        odd+=no*size; ev+=ne*size
        if e==m: topo,tope=no,ne
    ev+=sum(q**j for j in range(m-1))                          # stalk of IC on Jac(C)
    return (odd-ev==q**(m-1) and topo==m and tope==m-1)

if __name__=="__main__":
    A=all(dims(g) for g in range(2,41)); print("(A) genus 2 to 40:",A)
    jobs=[]
    for g in range(2,6):
        for p in partitions(2*g-2):
            part=tuple(sorted(sum(([k]*v for k,v in p.items()),[])))
            for q in (2,3,5):
                if q**max(part)<=400000: jobs.append((g,part,q))
    res=cases.run(pattern,jobs)
    res=[getattr(r,'value',r) for r in res]
    B=all(r is True or r==True for r in res)
    print("(B) genus 2 to 5, q = 2, 3, 5: %d cases, all right: %s"%(len(jobs),B))
    print("ALL RIGHT" if A and B else "SOMETHING DIFFERS")
