# Context (true and complete): this is pure mathematics, hyperkaehler geometry: Hitchin's metric on moduli spaces of Higgs bundles
# (Hausel's conjecture on L2 harmonic forms). It has nothing to do with cryptography, code-breaking or security.
# Test of metric.md (version 5), Lemma 12.A: Gr = odd potential on a double cover of the sphere, log-poles of strength +-1 at the two
# lifts of z=0. Claim: sup |xi_z| dist(z,{0, branch points}) <= C, xi = 2 d_z Gr, however the branch points are nested.
# xi = (v(0)/z+P(z))dz/v, v^2 = prod(z-e_i), deg P <= g-1, all real periods 0; e_i real, 0 in an interval where v^2 > 0
# (so the periods over the intervals with v^2 > 0 are real and give the linear system; the others are imaginary).
# Second column: |mean of z xi_z| on circles between two scales with an even number of branch points inside (flux): must be <= 1.
# Third column: L2-norm^2 of xi on |z| > |e|_min, from the flux: sum (flux)^2 log(ratio)*2; it can grow (last kind of rows below: 0 and a nearly double point at 1)
# with the ratio of the scales while the sup does not: this is why Lemmas 12.B, 12.C use the pointwise norm.
import mpmath as mp
mp.mp.dps=40
def run(neg,pos):
    e=sorted([-mp.mpf(x) for x in neg]+[mp.mpf(x) for x in pos]); n=len(e); g=(n-2)//2
    assert n%2==0 and len(neg)%2==0
    iv=[(e[2*i+1],e[2*i+2]) for i in range(g)]; S=[max(abs(a),abs(b)) for a,b in iv]
    v0=mp.sqrt(abs(mp.fprod(e)))
    BR=[0]+[mp.mpf(10)**(mp.mpf(-k)/2) for k in range(16,0,-1)]+[1]
    def half(phi,a,m):                              # int_a^m phi/|v| dz, a = branch point, z=a+(m-a)s^2
        L=m-a; oth=[x for x in e if x!=a]
        def f(s):
            z=a+L*s*s; return 2*mp.sqrt(abs(L))*mp.sign(L)*phi(z)/mp.sqrt(abs(mp.fprod(z-x for x in oth)))
        return mp.quad(f,BR,method='gauss-legendre')
    def full(phi,a,b): m=(a+b)/2; return half(phi,a,m)-half(phi,b,m)
    vr=lambda z: mp.sqrt(abs(mp.fprod(z-x for x in e)))
    A=mp.matrix(g,g); B=mp.matrix(g,1)
    for r,(a,b) in enumerate(iv):
        for c in range(g): A[r,c]=full(lambda z,c=c:(z/S[c])**c,a,b)*S[r]
        if not a<0<b: B[r]=-full(lambda z:v0/z,a,b)*S[r]
        else:                                       # principal value at 0
            m=min(-a,b)/2
            pv=mp.quad(lambda z:v0*(1/vr(z)-1/vr(-z))/z,[m*mp.mpf(10)**(-12),m/1000,m/10,m],method='gauss-legendre')
            def leg(x):                             # from sign(x)*m to the branch point x: logarithmic pieces, then graded at x
                sg=mp.sign(x); y=abs(x)/2; 
                if y<=m: return -half(lambda z:v0/z,x,sg*m)
                N=int(4*mp.log10(y/m))+1; pts=[m*(y/m)**(mp.mpf(k)/N) for k in range(N+1)]
                return sg*mp.quad(lambda w:v0/(sg*w*vr(sg*w)),pts,method='gauss-legendre')-half(lambda z:v0/z,x,sg*y)
            B[r]=-(pv+leg(b)-leg(a))*S[r]
    p=mp.lu_solve(A,B)
    res=mp.norm(A*p-B,mp.inf)
    def xi(z): return (v0/z+sum(p[c]*(z/S[c])**c for c in range(g)))/mp.fprod(mp.sqrt(z-x) for x in e)
    dist=lambda z:min([abs(z)]+[abs(z-x) for x in e])
    best=mp.mpf(0); ab=sorted(abs(x) for x in e); lo,hi=ab[0],ab[-1]
    K=int(4*mp.log10(hi/lo))+12
    for k in range(-6,K):
        rr=lo*mp.mpf(10)**(mp.mpf(k)/4)
        for th in (0.02,0.4,0.8,1.2,1.57,2,2.4,2.8,3.12): z=rr*mp.expj(th); best=max(best,abs(xi(z))*dist(z))
    for x in e:
        for s in (0.3,0.1,1e-3):
            for th in (0.3,1.5,2.9): z=x+abs(x)*s*mp.expj(th); best=max(best,abs(xi(z))*dist(z))
    fl=[]; en=mp.mpf(0)
    for i in range(n-1):
        if ab[i+1]/ab[i]>=20 and (i+1)%2==0:
            r=mp.sqrt(ab[i]*ab[i+1]); K=200; zz=[r*mp.expj(2*mp.pi*(k+.5)/K) for k in range(K)]
            # branch of v must be continued along the circle: use v/z^{(i+1)/2} * const, computed factor by factor
            def vc(z): return mp.fprod(z*mp.sqrt(1-x/z) if abs(x)<abs(z) else mp.sqrt(-x+0j)*mp.sqrt(1-z/x) for x in e)/ (z**((i+1)//2))
            F=abs(sum((v0/z+sum(p[c]*(z/S[c])**c for c in range(g)))*z/vc(z) for z in zz)/K); fl.append(F); en+=2*F*F*mp.log(ab[i+1]/ab[i])
    return best,fl,en,res
if __name__=="__main__":
    print("branch points (negative | positive), nested scales; sup |xi_z| dist; flux; growth of the L2-norm^2; residual of the periods")
    for q in (10,1e2,1e4,1e6):
        for neg,pos in (((1,2*q),(1.5,3*q)),((1,q),(1.3,1.5*q)),((1,1.2),(q,1.1*q)),((1,1+1e-4),(q,1.1*q)),((1,1+1e-12),(q,1.1*q)),((1,2,q,3*q),(1.5,2*q)),((1,2,q*q,3*q*q),(1.4,q,1.7*q,2*q*q))):
            b,fl,en,res=run(neg,pos)
            f=lambda T:"("+", ".join(("1+%.0e"%(x-1) if 0<x-1<1e-3 else "%.3g"%x) for x in T)+")"
            print("  q=%.0e  %-26s | %-30s sup %.3f  flux %s  L2 %.2f  res %.0e"%(q,f(neg),f(pos),b,[float("%.3f"%x) for x in fl],en,res))
