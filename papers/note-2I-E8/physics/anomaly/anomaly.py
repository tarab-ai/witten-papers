"""Subject: anomaly polynomials of 6d quantum field theories (mathematical physics); nothing here concerns cryptography.
Exact anomaly polynomial  a c2^2 + b c2 p1 + g p1^2 + d p2  of each of the 139 theories with N curves carrying e8, from the tensor branch
(Ohmori-Shimizu-Tachikawa-Yonekura), and the M5-brane charge Q read off from its dependence on N.
Inflow (Mekareeya-Ohmori-Tachikawa-Zafrir 1707.04370, 3.7-3.15, with k -> |Gamma| = 120, k-1/k -> chi = 9 - 1/120):
   I = |G|^2 Q^3/6 c2^2 - |G| Q^2/2 c2 I4 + Q (I4^2/2 - I8) + (I4 - |G| Q c2) J4 + const,   Q = int tr F^2 - chi/2.
Prediction for the theory of rho:  int tr F^2 = integer - c(rho)/120, and exactly (no 'mod 30')
   dim_H Higgs = 30 int tr F^2 + Delta eta(rho) + 128."""
import sys,io,contextlib,pathlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'all-rows'))
from fractions import Fraction as Q
with contextlib.redirect_stdout(io.StringIO()): from final import *
import sympy as sp                 # after the imports above, which define a function sp
HV={'su':lambda k:k,'so':lambda k:k-2,'sp':lambda k:k+1}; HE={'g2':4,'f4':9,'e6':12,'e7':18,'e8':30}
def hvee(a): return 1 if a is None else HE[a] if a in HE else HV[a[:2]](int(a[2:]))
def quiver(nd,ed,e,N):
    """N curves with e8; the last is followed by 1 2 2 3 1 5 1 3 2 2 1 [E8]; e8 sits on -12, a printed (12-j) means j extra -1 curves"""
    k,_=blow(nd,ed,e); nd=[list(x) for x in nd]; ed=[tuple(x) for x in ed]; last=6+k; nd[e]=[12,'e8']
    for _ in range(12-last): nd.append([1,None]); ed.append((e,len(nd)-1))
    link=[[1,None],[2,None],[2,'su2'],[3,'g2'],[1,None],[5,'f4'],[1,None],[3,'g2'],[2,'su2'],[2,None],[1,None]]; p=e
    for r in range(N):
        for x in link+([[12,'e8']] if r<N-1 else []): nd.append(list(x)); ed.append((p,len(nd)-1)); p=len(nd)-1
    return nd,ed
def solve(nd,ed,rhs):
    """eta^{-1} rhs on a tree by exact elimination from the leaves"""
    n=len(nd); nb=[[] for _ in nd]
    for x,y in ed: nb[x].append(y); nb[y].append(x)
    order=[0]; par={0:None}
    for x in order:
        for y in nb[x]:
            if y not in par: par[y]=x; order.append(y)
    d=[Q(c) for c,_ in nd]; r=[[Q(v) for v in x] for x in rhs]
    for x in order[:0:-1]:
        p=par[x]; d[p]-=1/d[x]; r[p]=[a+b/d[x] for a,b in zip(r[p],r[x])]
    assert all(x>0 for x in d); s=[None]*n
    for x in order: s[x]=[(a+(b if par[x] is not None else 0))/d[x] for a,b in zip(r[x],s[par[x]] if par[x] is not None else r[x])]
    return s
def poly(nd,ed):
    nT=len(nd); H=Q(0); W=0
    nb=[[] for _ in nd]
    for x,y in ed: nb[x].append(y); nb[y].append(x)
    for i,(n,a) in enumerate(nd):
        W+=V(a); H+=Hc(a,n)
        if a is None and n==2 and not any(nd[y][1] in('su2','sp1') for y in nb[i]): H+=1
    for x,y in ed:
        if nd[x][1] and nd[y][1]: H-=shared(nd[x][1],nd[y][1])
    v=[[Q(hvee(a)),Q(n-2,4)] for n,a in nd]; s=solve(nd,ed,v)
    gs=[sum(v[i][p]*s[i][q] for i in range(nT))/2 for p,q in((0,0),(0,1),(1,1))]
    A=gs[0]+Q(nT-W,24); B=2*gs[1]+Q(nT-W,48); G=gs[2]+(23*nT+7*(H-W))/5760; D=(-116*nT-4*(H-W))/5760
    return (A,B,G,D),29*nT+H-W,nT
# checks on known theories: E-string of rank 1; (2,0) theory of type A1 with its hypermultiplet
assert poly([[1,None]],[])[0]==(Q(13,24),Q(-11,48),Q(29*7,5760),Q(-116,5760)),poly([[1,None]],[])
assert poly([[2,None]],[])[0]==(Q(7,24),Q(1,48),Q(30,5760),Q(-120,5760)),poly([[2,None]],[])
c2,p1,p2,q,n=sp.symbols('c2 p1 p2 q n')
I4=(p1-2*c2)/4; chi=sp.Rational(9*120-1,120)
def inflow(Qs):
    """N-dependent part; the normal bundle of the M5 is C^2/Gamma x R: p1(N) = -2 c2, p2(N) = c2^2"""
    I8=sp.Rational(1,48)*(c2**2+p2-(-2*c2-p1)**2/4); J4=chi/48*(4*c2+p1)
    return sp.expand(120**2*Qs**3/6*c2**2-60*Qs**2*c2*I4+Qs*(I4**2/2-I8)+(I4-120*Qs*c2)*J4)
if __name__=='__main__':
    F=sp.Poly(inflow(n+q),n,c2,p1,p2); good=dimok=0; rows=[]
    for i,((r,b),h_) in enumerate(zip(L,H)):
        x=HM[h_[0]]; data=[poly(*quiver(*b,N)) for N in(1,2,3,4,5)]
        # finite differences: exact coefficients of N^3, N^2, N^1 for each of the four numbers
        co=[]
        for j in range(4):
            y=[d[0][j] for d in data]; P=sp.interpolate([(k+1,sp.Rational(v.numerator,v.denominator)) for k,v in enumerate(y)],n); co.append([sp.Poly(P,n).coeff_monomial(n**k) for k in(1,2,3,4)])
        q0=(co[0][1]-sp.Rational(120,4))/(120**2/sp.Integer(2))      # from the N^2 c2^2 term only
        ok=all(sp.simplify(F.coeff_monomial(n**k*m).subs(q,q0)-co[j][k-1])==0 for j,m in enumerate((c2**2,c2*p1,p1**2,p2)) for k in(1,2,3)) and all(c[3]==0 for c in co)
        inst=q0+chi/2; good+=ok and (inst+sp.Rational(int(x['c']),120)).is_integer
        eta=h(x['m']); pred=[30*(N+inst)+sp.Rational(eta.numerator,eta.denominator)+128 for N in(1,2,3)]; real=[d[1] for d in data[:3]]
        dm=all(sp.Rational(a.numerator,a.denominator)==p for a,p in zip(real,pred)); dimok+=dm
        rows.append((i,r,inst,x['c'],[int(v) for v in real],pred,ok,dm,data[0]))
    print('N-dependence of all four coefficients as the inflow formula predicts, and int tr F^2 = integer - c/120:',good,'of',len(rows))
    print('dim_H equal to 30 int tr F^2 + Delta eta + 128 as an integer, N = 1,2,3:',dimok,'of',len(rows))
    print('control: the same test with the opposite sign, int tr F^2 = integer + c/120, passes in only',sum(bool(r[6] and (r[2]-sp.Rational(int(r[3]),120)).is_integer) for r in rows),'cases')
    print('integer part of int tr F^2 at N = 0:',sorted(Counter(sp.ceiling(r[2]) for r in rows).items()))
    for i in(136,19,137,138):
        r=rows[i]; print({136:'trivial map',19:'19*',137:'A',138:'B'}[i],r[1],': int tr F^2 at N=1 =',1+r[2],' dim_H for N=1,2,3',r[4],' (alpha,beta,gamma,delta) at N=1 in units of 1/24, 1/48, 1/5760, 1/5760:',r[8][0][0]*24,r[8][0][1]*48,r[8][0][2]*5760,r[8][0][3]*5760,' tensors',r[8][2])
