# Context (true and complete): this is pure mathematics, hyperkaehler geometry: a test of Section 14 of a proof of Hausel's conjecture on harmonic forms (math/9805071)
# on numerical solutions of Hitchin's equations on closed surfaces of genus 2 and 3. It has nothing to do with cryptography, code-breaking or security.
"""Tested: the identity (e:E3)  2 pi sum c_k dx_k(v_c) = |v_c|^2 - (1/2) int dg_c ^ (Adot - Im tr(T^* a))  and the positivity (e:pos)  2 pi sum c_k dx_k(v_c) >= |v_c|^2/2.
Left side D: x_k is computed for the solutions at tau + delta and tau - delta, which are solved for separately; difference quotient. (x_k: winding/2 minus an integral of
grad chi_k . grad K; this is its definition by holonomy and curvature of the eigenline for the symmetrized metric, after Stokes' theorem.) G: |v_c|^2 as the minimum of the norm over the class. R: the right side of (e:E3), from the harmonic representative (a, psi).
All numbers for three grids, and extrapolated to grid size 0 from the two finest grids (error of the method: square of the grid size)."""
import sys,time; sys.path.insert(0,sys.argv[1]); from hitchin_fem import *
np.set_printoptions(linewidth=200,precision=5,suppress=True)
HZ=(.14,.1,.07); delta=.01
def surface(l,ang,P,r,hz,cuts):
    w1=l+0j; w2=l*ang; Q=[a*w1+b*w2 for a,b in P]
    for sm in(40,47,55,33):
        try: return Surface(w1,w2,Q,r,hz,[(Q[i],Q[j]) for i,j in cuts],smooth=sm)
        except AssertionError: pass
    raise SystemExit("no grid")
def at(M,H,tau): M.H=H.copy(); M.tau=np.array(tau,float); M.conv()
def matrices(S,beta,wind,tau,fix=None):
    M=Higgs(S,beta,wind)
    if fix: fix(S,M)
    M.solve(); n=max(1,int(np.ceil(np.abs(tau).max()/.5)))
    if np.any(tau):
        for _ in range(n): M.flow(np.array(tau)/n); M.solve()
    J=S.J; Gr,Ad,Ts=M.fields(np.eye(J)); H=M.H.copy(); D=np.zeros((J,J)); x=M.x(); f=M.f0(); worst=M.res
    for q in range(J):
        X=[]
        for s in(1,-1): at(M,H,tau); e=np.zeros(J); e[q]=s*delta; M.flow(e); worst=max(worst,M.solve()); X.append(M.x())
        D[:,q]=2*np.pi*(X[0]-X[1])/(2*delta)
    return x,f,M.alpha(),D,Gr,Gr+Ad-Ts,worst
def ext(v,HZ): return v[-1]+(v[-1]-v[-2])*HZ[-1]**2/(HZ[-2]**2-HZ[-1]**2)
def ratio(D,G,B):                                # least value of c.D c / c.G c on the span of the columns of B
    import scipy.linalg as la; d=B.T@(D+D.T)/2@B; g=B.T@G@B; return la.eigh(d,(g+g.T)/2,eigvals_only=True)
allrat=[]; allerr=[]
def run(name,l,ang,P,cuts,r,beta,wind,tau,B,half=1.,fix=None,nr=None):
    t=time.time(); res=[]; hzs=HZ if nr is None else [np.sqrt(r)/n for n in nr]
    for hz in hzs: S=surface(l,ang,P,r,hz,cuts); res.append(matrices(S,beta,wind,tau,fix))
    x,f,al,D,G,R=[ext([q[i] for q in res],hzs) for i in range(6)]; dm=min(abs(S.P[i]-S.P[j]+a*S.w1+b*S.w2) for i in range(S.J) for j in range(S.J) for a in(-1,0,1) for b in(-1,0,1) if (i,a,b)!=(j,0,0) and not(i==j))
    print("\n%s: genus %d, least distance of the clusters %.2f, r %.2f, nodes %d, tau %s, windings %s"%(name,1-S.euler//2,dm,r,S.n,list(tau),wind)); print("   |alpha|",abs(al),"  |f(0)|",f,"  x",x,"  residual %.0e"%max(q[6] for q in res))
    bb=B[:,0]; q=lambda A: half*(bb@A@bb)
    print("   c =",bb," D on the grids",np.array([q(z[3]) for z in res]),"->  %.6f"%q(D)); print("              G on the grids",np.array([q(z[4]) for z in res]),"->  %.6f"%q(G)); print("              R on the grids",np.array([q(z[5]) for z in res]),"->  %.6f"%q(R))
    Bd=abs(B.T@(D-R)@B).max()/abs(B.T@G@B).max(); et=abs(B.T@(R-G)@B).max()/abs(B.T@G@B).max(); ra=ratio(D,G,B); allrat.append((ra.min(),r)); allerr.append(Bd)
    if B.shape[1]>1: print("   matrix D\n",half*B.T@D@B,"\n   matrix G\n",half*B.T@G@B)
    print("   largest |D-R|/|G| %.1e   size of the last term of the identity %.1e   |D-G|/|G| %.1e   ratios D/G: %s   (%.0f s)"%(Bd,et,abs(B.T@(D-G)@B).max()/abs(B.T@G@B).max(),np.round(ra,5),time.time()-t),flush=True)
    return x,D,G
hexa=np.exp(1j*np.pi/3); two=[(1/3,1/3),(2/3,2/3)]; e2=np.array([[1.],[0.]])
if __name__=="__main__":
    part=sys.argv[2]
    if part=="A":
      print("PART A. genus 2, omega in H^0(K) with two simple zeros (second case), different sizes and distances of the zeros of q")
      for l,r in((14.,2.),(14.,1.),(14.,.5),(7.,1.),(7.,.5),(28.,4.)):
        run("A",l,hexa,two,[(0,1)],r,[.1,-.1],[1,0],[.6,0.],e2)
    if part=="B":
     print("PART B. the same surface, zeros of q close together (alpha -> 0), type (1,0) and points along the flow of v_c")
     for b in(.1,.01,1e-3,1e-5):
        for ta in(0.,1.5): run("B beta=%g"%b,14.,hexa,two,[(0,1)],2.,[b*np.exp(.7j),-b*np.exp(.7j)],[1,0],[ta,0.],e2)
    if part=="C":
     print("PART C. genus 3, four clusters (second case): 3 x 3 matrices")
     four=[(.12,.10),(.60,.17),(.20,.62),(.72,.66)]; B3=np.eye(4)[:,:3]
     for tau in([0.,0,0,0],[.7,-.4,.3,0]):
        run("C",16.,1j*np.exp(.1j),four,[(0,1),(2,3)],1.5,[.1,-.06+.05j,.08j,-.04-.13j],[1,0,0,0],tau,B3)
     run("C",16.,1j*np.exp(.1j),four,[(0,1),(2,3)],1.5,[.01,-.006+.005j,.008j,-.004-.013j],[1,1,-1,0],[.5,.9,-.3,0],B3)
    if part=="D":
     print("PART D. genus 2, omega in H^0(K x L), L not trivial (first case), computed on the double cover of genus 3; c is odd for the involution: 2 x 2 matrices")
     pm=[(.17,.13),(.24,.63),(.83,.87),(.76,.37)]; odd=np.array([[1.,0],[0,1],[-1,0],[0,-1]])
     def fix(S,M):                                # the root which is a zero of b at -P_2 has to be the image of the one at P_2 under the involution (s, sheet) -> (-s, other sheet)
        j,k=1,3; ring=lambda i: S.disc[i][S.nin:]; z=S.dn[S.nin:]; a=ring(j)[np.argmin(abs(np.angle(z/M.roots[j])))]; s,sh=S.sbase[a],a//S.N; w=[z[i] for i,n in enumerate(ring(k)) if S.dist(np.array([S.sbase[n]]),-s)[0]<1e-7 and n//S.N!=sh]; assert len(w)==1
        if (np.conj(w[0])*M.roots[k]).real<0: M.roots[k]=-M.roots[k]
        for t in(S.chart==k,): zq=np.einsum('qk,tk->tq',M.lam,S.Z[t]); b,c=M.bc(k,zq); M.f[t,:,0,1]=b; M.f[t,:,1,0]=c
        M.init()
     for b,tau in((.1,[0.,0,0,0]),(.1,[.8,-.5,-.8,.5]),(.01,[.8,.3,-.8,-.3])):
        b1,b2=b*np.exp(.4j),b*.7*np.exp(-1.1j); x,D,G=run("D beta=%g"%b,16.,1j*np.exp(.1j),pm,[(0,1),(2,3)],1.5,[b1,b2,-b1,-b2],[1,0,1,0],tau,odd,.5,fix,(8,12,18)); print("   symmetry: x(sigma z)+x(z) = ",x[:2]+x[2:]," (integers)")
    if part=="E":
     print("PART E. the last term of the identity made large: S_kappa close to the zeros (r small), fine grids. Here D has to agree with R and not with G")
     for r,b,ta in((.25,.01,.6),(.25,.01,1.5),(.1,.002,1.5),(.1,.002,3.),(.3,.1,1.5)): run("E beta=%g"%b,7.,hexa,two,[(0,1)],r,[b*np.exp(.7j),-b*np.exp(.7j)],[1,0],[ta,0.],e2,nr=(10,14,20))
    print("\nSUMMARY of part %s: %d cases. Largest deviation from the identity |D-R|/|G|: %.1e.  Least ratio D/G over all cases and all c: %.4f (the paper claims >= 1/2 for large r)"%(part,len(allrat),max(allerr),min(a for a,_ in allrat)))
