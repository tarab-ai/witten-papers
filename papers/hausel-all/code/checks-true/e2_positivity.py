# Context (true and complete): pure mathematics, hyperkaehler geometry: a test of Section 14 of a proof of Hausel's conjecture on harmonic forms (math/9805071)
# on numerical solutions of Hitchin's equations on closed surfaces of genus 2 and 3. It has nothing to do with cryptography, code-breaking or security.
"""The test of e1_positivity.py again, with a second program: other and finer grids, exact derivatives in Newton's method, another linear solver, difference step .0025 in place of .01.
The formulas are the same as in hitchin_fem.py, so this is no independent derivation; independent values (without finite elements) are in ../referee/checks-final/t1_scalar.py.
wlab/ is a copy of lib/wlab of 28 December 2026. Call: python -B -I e2_positivity.py [parts, default ABCDE] [number of processes, default 4].
D = 2 pi dx(v) from solutions at tau +- delta, G = |v|^2, R = right side of (e:E3), all extrapolated to grid size 0 from the two finest of three grids.
"last term" is |R-G|/|G|, the size of the last term of (e:E3). R uses (e:E1), which holds exactly for the finite elements; what is compared is dx(v) with -int dg ^ Adot."""
import pathlib,sys,time; sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[0])); import numpy as np, scipy.linalg as la
from wlab import cases; from wlab.surface import Surface; from wlab.hitchin import Higgs,extrapolate
hexa=np.exp(1j*np.pi/3); two=[(1/3,1/3),(2/3,2/3)]; four=[(.12,.10),(.60,.17),(.20,.62),(.72,.66)]; pm=[(.17,.13),(.24,.63),(.83,.87),(.76,.37)]; c2=[(0,1),(2,3)]
def partner_roots(S,beta,wind):
    """part D: the zero of b at P_{j+2} = -P_j is the image of the one at P_j under the involution (s, sheet) -> (-s, other sheet)"""
    M=Higgs(S,beta,wind); R=M.roots
    for j,k in((0,2),(1,3)):
        if wind[j]: continue
        z=S.dn[S.nin:]; a=S.ring(j)[np.argmin(abs(np.angle(z/R[j])))]; w=[z[i] for i,n in enumerate(S.ring(k)) if S.dist(np.array([S.sbase[n]]),-S.sbase[a])[0]<1e-7 and n//S.N!=a//S.N]; assert len(w)==1
        if (np.conj(w[0])*R[k]).real<0: R[k]=-R[k]
    return R
def case(name,l,ang,P,cuts,r,beta,wind,tau,B,half=1.,nr=None,odd=False):
    np.set_printoptions(linewidth=200,precision=5,suppress=True); t=time.time(); B=np.array(B,float); out=[]; nr=nr or [int(np.ceil(np.sqrt(r)/h-1e-9)) for h in(.14,.1,.07)]
    for n in nr:
        S=Surface(l,l*ang,[l*(a+b*ang) for a,b in P],r,n,cuts); M=Higgs(S,beta,wind,roots=partner_roots(S,beta,wind) if odd else None,tau=tau); g,a,s=M.tangent(); out.append((2*np.pi*M.dx(),g,g+a-s,M.x()))
    h=[1/n for n in nr]; D,G,R,x=[extrapolate([o[i] for o in out],h) for i in range(4)]; p=lambda A: half*B.T@A@B; big=abs(p(G)).max(); d=p(D); rat=la.eigh((d+d.T)/2,p(G+G.T)/2,eigvals_only=True); dev,last=abs(p(D-R)).max()/big,abs(p(R-G)).max()/big
    print("%s: genus %d, r %g, beta %s, tau %s, windings %s, %d nodes\n   x %s  first entry of D %.6f  G %.6f  R %.6f\n   |D-R|/|G| %.1e, last term %.1e, ratios D/G %s (%.0f s)"%(name,S.genus,r,np.round(beta,5),list(tau),wind,S.n,x,p(D)[0,0],p(G)[0,0],p(R)[0,0],dev,last,rat,time.time()-t)); return name,dev,last,rat.min(),p(D),p(G)
def all_cases():
    e2=[[1.],[0.]]; B3=np.eye(4)[:,:3].tolist(); o=[[1.,0],[0,1],[-1,0],[0,-1]]; w=np.exp(.7j); L=[]
    for r,b,ta in((.1,.002,3.),(.1,.002,1.5),(.25,.01,.6),(.25,.01,1.5),(.3,.1,1.5)): L.append(("E",7.,hexa,two,[(0,1)],r,[b*w,-b*w],[1,0],[ta,0.],e2,1.,(10,14,20)))
    for tau in([0.,0,0,0],[.7,-.4,.3,0]): L.append(("C",16.,1j*np.exp(.1j),four,c2,1.5,[.1,-.06+.05j,.08j,-.04-.13j],[1,0,0,0],tau,B3))
    L.append(("C",16.,1j*np.exp(.1j),four,c2,1.5,[.01,-.006+.005j,.008j,-.004-.013j],[1,1,-1,0],[.5,.9,-.3,0],B3))
    for b,tau in((.1,[0.,0,0,0]),(.1,[.8,-.5,-.8,.5]),(.01,[.8,.3,-.8,-.3])): b1,b2=b*np.exp(.4j),b*.7*np.exp(-1.1j); L.append(("D",16.,1j*np.exp(.1j),pm,c2,1.5,[b1,b2,-b1,-b2],[1,0,1,0],tau,o,.5,(8,12,18),True))
    for l,r in((14.,2.),(14.,1.),(14.,.5),(7.,1.),(7.,.5),(28.,4.)): L.append(("A",l,hexa,two,[(0,1)],r,[.1,-.1],[1,0],[.6,0.],e2))
    for b in(.1,.01,1e-3,1e-5): L+=[("B",14.,hexa,two,[(0,1)],2.,[b*w,-b*w],[1,0],[ta,0.],e2) for ta in(0.,1.5)]
    return L
if __name__=="__main__":
    W=int(sys.argv[2]) if len(sys.argv)>2 else 4
    t=time.time(); parts=sys.argv[1] if len(sys.argv)>1 else "ABCDE"; R=cases.run(case,[c for c in all_cases() if c[0] in parts],workers=W,memory_gb=2.5)
    print("%d cases: largest |D-R|/|G| %.1e, least ratio D/G %.4f; %.0f s in all"%(len(R),max(q[1] for q in R),min(q[3] for q in R),time.time()-t))
