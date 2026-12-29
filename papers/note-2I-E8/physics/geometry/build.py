"""Try to realise a linear diagram (left to right, last curve = the e8 curve) by a toric Weierstrass model.
Gauge algebras -> minimal orders; so7/so8 are obtained by tuning the leading coefficients on that curve. Several seeds and order choices."""
import itertools, random
from toric import *
LOW={None:[(0,0)],'su2':[(1,2),(2,2)],'su3':[(2,2)],'g2':[(2,3)],'so7':[(2,3)],'so8':[(2,3)],'f4':[(3,4)],'e6':[(3,4)],'e7':[(3,5)],'e8':[(4,5)]}
def setres(M,h,w,i,poly):
    """overwrite the coefficients of the monomials of exact order on D_i so that the residual equals poly (support must fit)"""
    a=M.order(h,w,i); P=sp.Poly(poly,t)
    sup={ords(M.v,m,w)[i-1]:m for m in h if ords(M.v,m,w)[i]==a}
    for (k,),c in P.terms(): 
        if k not in sup: return False
    for k,m in sup.items(): h[m]=int(P.coeff_monomial(t**k))
    return True
def tune(M,i,alg,rng):
    a,F=M.resid(M.f,4,i); b,G=M.resid(M.g,6,i)
    if (a,b)!=(2,3): return False
    Sf={ords(M.v,m,4)[i-1] for m in M.f if ords(M.v,m,4)[i]==2}; Sg={ords(M.v,m,6)[i-1] for m in M.g if ords(M.v,m,6)[i]==3}
    l=sp.symbols('l0:4'); 
    if alg=='so7':
        lam=l[0]+l[1]*t; u=sp.symbols('u0:3'); mu=u[0]+u[1]*t+u[2]*t**2
        f2=sp.expand(mu-lam**2); g3=sp.expand(-lam*mu)
    else:
        lam=l[0]+l[1]*t; nu=l[2]+l[3]*t; u=()
        f2=sp.expand(-(lam**2+lam*nu+nu**2)); g3=sp.expand(lam*nu*(lam+nu))
    eqs=[sp.Poly(f2,t).coeff_monomial(t**k) for k in range(0,3) if k not in Sf]+[sp.Poly(g3,t).coeff_monomial(t**k) for k in range(0,4) if k not in Sg]
    eqs=[e for e in eqs if e!=0]; var=list(l[:2] if alg=='so7' else l)+list(u)
    for sol in (sp.solve(eqs,var,dict=True) if eqs else [{}]):
        free={x:rng.randint(1,9)*rng.choice([1,-1]) for x in var if x not in sol}
        val={x:sp.sympify(sol.get(x,x)).subs(free) for x in var}; val.update(free)
        F2=sp.expand(f2.subs(val)); G3=sp.expand(g3.subs(val))
        if sp.Poly(F2,t).is_zero and sp.Poly(G3,t).is_zero: continue
        if not all(sp.sympify(c).is_integer for c in sp.Poly(F2+G3+t**9,t).coeffs()): continue
        if setres(M,M.f,4,i,F2) and setres(M,M.g,6,i,G3): return True
    return False
def realise(n,algs,seeds=4,verbose=False):
    opts=[LOW[a] for a in algs]; tried=0; last=None
    for choice in itertools.product(*opts):
        lof=[0]+[c[0] for c in choice]+[0]; log=[0]+[c[1] for c in choice]+[0]
        for s in range(seeds):
            M=Model(n,lof,log,seed=s); rng=random.Random(s); tried+=1
            if not all(M.f) or not M.g: continue
            T=[i+1 for i,a in enumerate(algs) if a in('so7','so8')]; okt=True
            for rnd in range(6):
                for i in (T if rnd%2==0 else T[::-1]): okt=okt and tune(M,i,algs[i-1],rng)
                if not okt or all(kodaira(M,i)[0][1:]==(algs[i-1],) for i in T if isinstance(kodaira(M,i)[0],tuple)): break
            if not okt: last=('tuning impossible',choice); continue
            ok,r=report(M,algs,leaves=12-n[-1])
            if ok: return True,choice,r
            last=(choice,r)
    return False,tried,last
