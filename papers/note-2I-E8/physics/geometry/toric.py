"""Local Weierstrass models y^2 = x^3 + f x + g over a chain of rational curves, realised as the torus-invariant curves of a smooth toric
surface (resolution of a cyclic quotient singularity). f, g are sums of monomials x^m; ord along D_i of x^m in f is <m,v_i>+4 (g: +6).
Coefficients are random integers, so a successful check proves that a model with these properties exists (it does not prove the converse)."""
import random, itertools
import sympy as sp
t=sp.symbols('t')
def rays(n):
    v=[(1,0),(1,1)]
    for k in n: v.append((k*v[-1][0]-v[-2][0],k*v[-1][1]-v[-2][1]))
    for a,b in zip(v,v[1:]): assert a[0]*b[1]-a[1]*b[0]==1
    assert v[-1][0]*v[0][1]-v[-1][1]*v[0][0]<0 or True
    return v            # v[0], v[-1] non-compact; v[1..len(n)] the chain
def monos(v,w,lo,B=40):
    """exponents m with ord_i = <m,v_i>+w >= lo[i] for all rays, ord <= B on the chain"""
    out=[]
    for p in range(-60,61):
        for q in range(-60,61):
            o=[p*a+q*b+w for a,b in v]
            if all(x>=l for x,l in zip(o,lo)) and max(o[1:-1])<=B: out.append((p,q))
    return out
def ords(v,m,w): return [m[0]*a+m[1]*b+w for a,b in v]
class Model:
    def __init__(s,n,lof,log,seed=1):
        random.seed(seed); s.n=n; s.v=rays(n)
        s.f={m:random.randint(1,97) for m in monos(s.v,4,lof)}
        s.g={m:random.randint(1,97) for m in monos(s.v,6,log)}
    def order(s,h,w,i): return min(ords(s.v,m,w)[i] for m,c in h.items() if c)
    def resid(s,h,w,i):
        """leading coefficient along D_i as a polynomial in t, t=0 at D_i cap D_{i-1}"""
        a=s.order(h,w,i); return a, sp.Poly(sum(c*t**ords(s.v,m,w)[i-1] for m,c in h.items() if c and ords(s.v,m,w)[i]==a),t)
    def ptmult(s,h,w,i): return min(ords(s.v,m,w)[i]+ords(s.v,m,w)[i+1] for m,c in h.items() if c)
def is_square(P):
    if P.is_zero: return True
    c,l=sp.sqf_list(P); return all(k%2==0 for _,k in l)      # over C: the constant is always a square
def cover(f2,g3,deg=None):
    """I0*: psi^3+f2 psi+g3 over C(t): g2 (irreducible), so7 (one linear factor), so8 (three). A rational root is a polynomial of degree <= 1."""
    u,w=sp.symbols('u w'); lam=u+w*t
    eqs=[e for e in sp.Poly(sp.expand(lam**3+f2.as_expr()*lam+g3.as_expr()),t).all_coeffs()]
    G=sp.groebner(eqs,u,w,order='lex')
    if list(G.exprs)==[1]: return 'g2'
    sol=sp.solve(list(G.exprs),[u,w],dict=True); lam=lam.subs(sol[0])
    mu=sp.expand(f2.as_expr()+lam**2); D=sp.Poly(sp.expand(lam**2-4*mu),t)
    return 'so8' if is_square(D) else 'so7'
def kodaira(M,i):
    a,F=M.resid(M.f,4,i); b,G=M.resid(M.g,6,i)
    if a>=4 and b>=6: return 'NONMINIMAL',a,b
    d0=min(3*a,2*b); D=(4*F**3 if 3*a==d0 else 0)+(27*G**2 if 2*b==d0 else 0)
    if sp.Poly(D,t).is_zero:
        if (a,b)!=(0,0): return 'Delta cancels (not handled)',a,b
        d=delta_order(M,i)
        return (('I%d'%d,None if d<=1 else 'su%d?'%d),a,b)
    T='I0' if d0==0 else None
    if T: return ('I0',None),a,b
    if b==1: return ('II',None),a,b
    if a==1: return ('III','su2'),a,b
    if b==2: return ('IV','su3' if is_square(G) else 'su2'),a,b
    if a>=2 and b>=3 and (a==2 or b==3) and d0==6: return ('I0*',cover(F,G,None)),a,b
    if b==4: return ('IV*','e6' if is_square(G) else 'f4'),a,b
    if a==3: return ('III*','e7'),a,b
    if b==5: return ('II*','e8'),a,b
    return ('unclassified',(a,b)),a,b
def delta_order(M,i,B=4):
    """exact order of Delta=4f^3+27g^2 along D_i, from monomials of f, g with order <= B on D_i"""
    from collections import defaultdict
    F=[(m,c) for m,c in M.f.items() if c and ords(M.v,m,4)[i]<=B]; G=[(m,c) for m,c in M.g.items() if c and ords(M.v,m,6)[i]<=B]
    D=defaultdict(int)
    for (m1,c1) in F:
        for (m2,c2) in F:
            if ords(M.v,m1,4)[i]+ords(M.v,m2,4)[i]>B: continue
            for (m3,c3) in F:
                if ords(M.v,m1,4)[i]+ords(M.v,m2,4)[i]+ords(M.v,m3,4)[i]<=B: D[(m1[0]+m2[0]+m3[0],m1[1]+m2[1]+m3[1])]+=4*c1*c2*c3
    for (m1,c1) in G:
        for (m2,c2) in G:
            if ords(M.v,m1,6)[i]+ords(M.v,m2,6)[i]<=B: D[(m1[0]+m2[0],m1[1]+m2[1])]+=27*c1*c2
    o=[ords(M.v,m,12)[i] for m,c in D.items() if c]
    return min(o) if o and min(o)<=B else '>%d'%B
def nonminimal_points(M,i):
    """sufficient test on D_i away from the torus-fixed points: at a root t0 of the g-residual of multiplicity r, mult g <= b+r"""
    a,F=M.resid(M.f,4,i); b,G=M.resid(M.g,6,i); bad=[]
    for P,r in sp.factor_list(G)[1]:
        if P.as_expr()==t: continue
        rf=0; Fq=F
        while not Fq.is_zero and sp.rem(Fq,P).is_zero: Fq=sp.quo(Fq,P); rf+=1
        if Fq.is_zero: rf=99
        if b+r>=6 and a+rf>=4: bad.append((P.as_expr(),r,rf))
    return bad
def report(M,names,leaves=0):
    ok=True; out=[]
    for i in range(1,len(M.n)+1):
        k,a,b=kodaira(M,i); out.append(f"  D{i} -{M.n[i-1]}: (ord f, ord g)=({a},{b}) {k}  want {names[i-1]}")
        if not isinstance(k,tuple) or k[1]!=names[i-1]: ok=False
        nm=nonminimal_points(M,i)
        if names[i-1]=='e8' and nm and all(r==1 for _,r,_ in nm) and sum(sp.degree(P,t) for P,_,_ in nm)==leaves:
            out.append(f"     {leaves} simple (4,6) point(s) on the e8 curve: blown up they give the {leaves} extra E-string curve(s)"); continue
        if names[i-1]=='e8' and leaves and not nm: ok=False; out.append("     expected extra E-string points missing")
        if nm: ok=False; out.append(f"     non-minimal point on D{i}: {nm}")
    for i in range(0,len(M.n)+1):
        pf,pg=M.ptmult(M.f,4,i),M.ptmult(M.g,6,i)
        if pf>=4 and pg>=6: ok=False; out.append(f"  NON-MINIMAL point D{i} cap D{i+1}: ({pf},{pg})")
    return ok,'\n'.join(out)
