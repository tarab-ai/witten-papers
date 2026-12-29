"""Independent check of models.json (does not import toric.py/build.py). For each compact curve D_i, in the affine chart with coordinates
(u,z), D_{i-1}={u=0}, D_i={z=0}: exact orders of f, g, Delta along D_i; all non-minimal points on D_i (gcd of the conditions f in m^4,
g in m^6), including the corner u=0; monodromy over C(u). Squares are tested on P^1 (the order at infinity is counted)."""
import json, sys
import sympy as sp
u,z,psi=sp.symbols('u z psi')
def coeffs(terms,v,i,w,K):
    """z-expansion of a section of -wK in chart (v_{i-1},v_i): list of polynomials in u, z^0..z^K"""
    C=[sp.Integer(0)]*(K+1)
    for p,q,c in terms:
        a=p*v[i-1][0]+q*v[i-1][1]+w; k=p*v[i][0]+q*v[i][1]+w
        assert a>=0 and k>=0
        if k<=K: C[k]+=c*u**a
    return [sp.Poly(x,u) for x in C]
def mul(A,B,K):
    C=[sp.Poly(0,u)]*(K+1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):
            if i+j<=K: C[i+j]=C[i+j]+x*y
    return C
def order(C): return next((k for k,x in enumerate(C) if not x.is_zero),None)
def square_on_P1(P,deg):
    """P: affine polynomial of a section of O(deg) on P^1; a square iff every zero, the one at infinity included, has even order"""
    if P.is_zero: return True
    _,l=sp.sqf_list(P); return all(k%2==0 for _,k in l) and (deg-P.degree())%2==0
def monodromy_I0s(F2,G3,m):
    # rational root lambda of psi^3+F2 psi+G3: a polynomial of degree <= 1 (section of O(1) on a -3 curve; O(0) on -4)
    dl=(-2*(m-2)+2*m)//2 if False else {3:1,4:0}.get(m,1)
    cs=sp.symbols('c0:%d'%(dl+1)); lam=sum(c*u**k for k,c in enumerate(cs))
    eqs=sp.Poly(sp.expand(lam**3+F2.as_expr()*lam+G3.as_expr()),u).all_coeffs()
    G=sp.groebner(eqs,*cs,order='lex')
    if list(G.exprs)==[1]: return 'g2'
    sol=sp.solve(list(G.exprs),cs,dict=True)[0]; lam=sp.expand(lam.subs(sol))
    mu=sp.expand(F2.as_expr()+lam**2); D=sp.Poly(sp.expand(lam**2-4*mu),u)
    return 'so8' if square_on_P1(D,2*dl) else 'so7'
def check(model):
    v=[tuple(x) for x in model['rays']]; n=model['curves']; al=model['algebras']; N=len(n); ok=True; lines=[]
    for i in range(1,N+1):
        m=n[i-1]; F=coeffs(model['f'],v,i,4,7); G=coeffs(model['g'],v,i,6,9)
        F3=mul(mul(F,F,13),F,13); G2=mul(G,G,13); D=[4*a+27*b for a,b in zip(F3,G2)]
        a,b,d=order(F),order(G),order(D)
        if a is None: a=99
        if b is None: b=99
        # non-minimal points on D_i in this chart (u=0 is the corner with D_{i-1})
        conds=[sp.diff(F[k].as_expr(),u,j) for k in range(4) for j in range(4-k)]+[sp.diff(G[k].as_expr(),u,j) for k in range(6) for j in range(6-k)]
        g=sp.Integer(0)
        for c in conds: g=sp.gcd(g,c)
        g=sp.Poly(g,u) if g!=0 else None
        nm = 'whole curve' if g is None else g.degree()
        # Kodaira type and algebra
        if a>=4 and b>=6: T,A='non-minimal','-'
        elif d==0: T,A='I0',None
        elif a==0 and b==0: T,A='I%d'%d,(None if d==1 else 'su/sp(%d)?'%d)
        elif (a,b,d)==(1,1,2) or (b==1 and d==2): T,A='II',None
        elif a==1 and d==3: T,A='III','su2'
        elif b==2 and d==4: T,A='IV',('su3' if square_on_P1(G[2],-6*(m-2)+2*m) else 'su2')
        elif d==6 and a>=2 and b>=3: T,A='I0*',monodromy_I0s(F[2],G[3],m)
        elif b==4 and d==8: T,A='IV*',('e6' if square_on_P1(G[4],-6*(m-2)+4*m) else 'f4')
        elif a==3 and d==9: T,A='III*','e7'
        elif b==5 and d==10: T,A='II*','e8'
        else: T,A='other (%d,%d,%d)'%(a,b,d),'?'
        exp = (12-m) if al[i-1]=='e8' else 0
        good = A==al[i-1] and nm==exp and (g is None or exp==0 or (sp.sqf_list(g)[1] and all(k==1 for _,k in sp.sqf_list(g)[1]) and g.eval(0)!=0))
        ok&=bool(good)
        lines.append(f"  D{i} -{m}: ord(f,g,Delta)=({a},{b},{d}) {T:4s} {str(A):5s} want {str(al[i-1]):5s} non-minimal points on D{i} (corner with D{i-1} included): {nm}{'  <- the extra E-string' if exp else ''}  {'ok' if good else 'FAIL'}")
    # the last corner D_N cap D_{N+1}
    # (different monomials cannot cancel, so the multiplicity there is the smallest ord_N + ord_{N+1} of a monomial)
    od=lambda p,q,i,w:p*v[i][0]+q*v[i][1]+w
    fm=min((od(p,q,N,4)+od(p,q,N+1,4) for p,q,c in model['f'] if c),default=99); gm=min((od(p,q,N,6)+od(p,q,N+1,6) for p,q,c in model['g'] if c),default=99)
    lines.append(f"  corner D{N} cap D{N+1}: multiplicity (f,g)=({fm},{gm}) {'ok' if not(fm>=4 and gm>=6) else 'FAIL'}"); ok&= not(fm>=4 and gm>=6)
    return ok,lines
if __name__=='__main__':
    for s,mdl in json.load(open(sys.argv[1] if len(sys.argv)>1 else 'models.json')).items():
        ok,l=check(mdl); print(('VERIFIED  ' if ok else 'FAILED    ')+mdl['name']+':  '+s); print('\n'.join(l)); sys.stdout.flush()
