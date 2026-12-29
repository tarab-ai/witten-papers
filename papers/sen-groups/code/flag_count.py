# Context (true and complete): pure mathematics, hyperkaehler geometry: L2 harmonic forms on moduli spaces of
# magnetic monopoles on R^3 (generalised Sen conjecture). Nothing here concerns cryptography, code-breaking or security.
# Enumerate based rational maps P^1 -> flags of k^3 of degree (m1,m2) over F_Q, with the invertible function
# D = Res(q1,a) Res(q2,d) / Res(q1,q2) of torus weight m1 a1 + m2 a2, and compare sum_x chi(D(x)) with the product formula.
import itertools, sys
def pmul(f,g,Q):
    r=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        if x:
            for j,y in enumerate(g): r[i+j]=(r[i+j]+x*y)%Q
    return r
def trim(f):
    f=list(f)
    while f and f[-1]==0: f.pop()
    return f
def pmod(f,g,Q):
    f=trim(f); g=trim(g); inv=pow(g[-1],-1,Q)
    while len(f)>=len(g):
        c=f[-1]*inv%Q; s=len(f)-len(g)
        for i,y in enumerate(g): f[i+s]=(f[i+s]-c*y)%Q
        f=trim(f)
    return f
def pgcd(f,g,Q):
    f=trim(f); g=trim(g)
    while g: f,g=g,pmod(f,g,Q)
    return f
def det_poly(M,Q):               # determinant of a matrix of polynomials in t (lists), by expansion
    n=len(M)
    if n==0: return [1]
    if n==1: return trim(M[0][0])
    tot=[0]
    for j in range(n):
        if trim(M[0][j]):
            m=det_poly([r[:j]+r[j+1:] for r in M[1:]],Q)
            p=pmul(M[0][j],m,Q) if m else [0]
            s=-1 if j%2 else 1
            L=max(len(tot),len(p)); tot=[((tot[i] if i<len(tot) else 0)+s*(p[i] if i<len(p) else 0))%Q for i in range(L)]
    return trim(tot)
def res_mult(q,f,Q):             # prod over roots x of monic q of f(x); f = list of coefficients in z, each a poly in t
    n=len(q)-1                   # = det of multiplication by f on k[t][z]/(q), q = list of polys in t, monic
    cols=[]
    cur=[[0] for _ in range(n)]
    # reduce f*z^i mod q
    def red(h):
        h=[list(c) for c in h]
        while len(h)>n:
            c=h.pop(); s=len(h)-n
            for i in range(n):
                p=pmul(c,q[i],Q)
                L=max(len(h[i+s]),len(p)); h[i+s]=[((h[i+s][k] if k<len(h[i+s]) else 0)-(p[k] if k<len(p) else 0))%Q for k in range(L)]
        return h+[[0]]*(n-len(h))
    for i in range(n): cols.append(red([[0]]*i+[list(c) for c in f]))
    return det_poly(cols,Q)
def lead(p): return p[-1]
def count(m1,m2,Q,ordr):
    # characters of order ordr | Q-1 : returns table of values of log(D) mod ordr, via a primitive root
    g=next(x for x in range(1,Q) if all(pow(x,(Q-1)//p,Q)!=1 for p in range(2,Q) if (Q-1)%p==0)) if Q>2 else 1
    log={pow(g,i,Q):i for i in range(Q-1)}
    cnt=[0]*max(1,Q-1); bad=0
    R=range(Q)
    for q1l in itertools.product(R,repeat=m1):
        q1=list(q1l)+[1]
        for a in itertools.product(R,repeat=m1):
            for d in itertools.product(R,repeat=m2):
                ad=pmul(list(a),list(d),Q)
                for b in itertools.product(R,repeat=m1):
                    if len(pgcd(pgcd(q1,a,Q),b,Q))!=1: continue
                    for q2l in itertools.product(R,repeat=m2):
                        q2=list(q2l)+[1]
                        # c = -(a d + b q2)/q1
                        s=pmul(list(b),q2,Q); L=max(len(s),len(ad))
                        s=[-((s[i] if i<len(s) else 0)+(ad[i] if i<len(ad) else 0))%Q for i in range(L)]
                        if pmod(s,q1,Q): continue
                        # quotient degree < m2 automatically
                        c=[0]*m2; r=trim(s)
                        while len(r)>=len(q1):
                            k=len(r)-len(q1); x=r[-1]; c[k]=x
                            for i,y in enumerate(q1): r[i+k]=(r[i+k]-x*y)%Q
                            r=trim(r)
                        if len(pgcd(pgcd(q2,d,Q),c,Q))!=1: continue
                        # D by the unipotent action a->a+t b, q2->q2-t d and then q1->q1+u a..., ratio of leading coefficients in t
                        A=[[a[i],b[i]] for i in range(m1)]
                        Q2=[[q2[i],(-d[i])%Q] for i in range(m2)]+[[1]]
                        Dd=[[x] for x in d]; Q1=[[x] for x in q1]
                        den=res_mult(Q1,Q2,Q); n1=res_mult(Q1,A,Q); n2=res_mult(Q2,Dd,Q)
                        if not den or not n1 or not n2:
                            # both unipotents: a'=a+t b, q2'=q2-t d, then q1'=q1+u a', d'=d-u c with u = t^3 or 1
                            for u in ([0,0,0,1],[1]):
                                def pad(p,L): return p+[0]*(L-len(p))
                                Q1b=[[(x+y)%Q for x,y in zip(pad([q1[i]],8),pad(pmul(u,A[i],Q),8))] for i in range(m1)]+[[1]]
                                Db=[[(x-y)%Q for x,y in zip(pad([d[i]],8),pad(pmul(u,[c[i]],Q),8))] for i in range(m2)]
                                den=res_mult(Q1b,Q2,Q); n1=res_mult(Q1b,A,Q); n2=res_mult(Q2,Db,Q)
                                if den and n1 and n2: break
                        if not den or not n1 or not n2: bad+=1; cnt[0]+=0; continue
                        num=pmul(n1,n2,Q); assert len(trim(num))==len(den),(q1,a,b,c,d,q2,num,den)
                        # D constant in t: check proportionality
                        D=lead(trim(num))*pow(lead(den),-1,Q)%Q
                        assert trim(num)==[D*x%Q for x in den]
                        cnt[log[D]]+=1
    return cnt,bad
def predicted(m1,m2,Q,q):
    # coefficient of t1^m1 t2^m2 in prod_{alpha} (1-Q^{q h} t^{q alpha})/(1-Q^{q h+1} t^{q alpha}), h=height
    if m1%q or m2%q: return 0
    a,b=m1//q,m2//q
    def f(n,h): return 1 if n==0 else (Q**(q*h+1))**n-(Q**(q*h))*(Q**(q*h+1))**(n-1)
    return sum(f(a-n,1)*f(b-n,1)*f(n,2) for n in range(min(a,b)+1))
if __name__=="__main__":
    import cmath
    for (m1,m2,Q) in [(1,1,2),(1,1,3),(1,1,5),(2,0,3),(2,1,2),(2,1,3),(1,2,3),(2,2,2),(2,2,3),(1,1,7),(3,1,2)]:
        if m2==0: continue
        cnt,bad=count(m1,m2,Q,None)
        tot=sum(cnt)+bad
        out=[f"m=({m1},{m2}) Q={Q}: number of maps {tot}, product formula {predicted(m1,m2,Q,1)}, maps where D was not computed {bad}"]
        for q in range(2,Q):
            if (Q-1)%q==0 and bad==0:
                s=sum(c*cmath.exp(2j*cmath.pi*i/q) for i,c in enumerate(cnt))
                out.append(f"   character of order {q}: sum {s.real:.6f}{s.imag:+.6f}i, product formula {predicted(m1,m2,Q,q)}")
        print("\n".join(out)); sys.stdout.flush()
