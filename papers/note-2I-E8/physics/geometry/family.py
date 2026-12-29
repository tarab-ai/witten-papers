"""Subject: algebraic geometry of elliptic fibrations (F-theory, mathematical physics); nothing here concerns cryptography.
One family for both new theories: y^2 = x^3 + t x + s t^2 + c s^3 t^3 + s^6 t^5  on the toric surface with chain 2 3 1 3 2 2 1 12 (s=0 is D0, t=0 is D1).
c = 1: so7 on the second curve. Every other c: g2 (a root of psi^3+u psi+u^2+c u^3 linear in u must be -u, which forces c=1).
Found by removing monomials from models.json as long as verify.py accepted the model, then simplified by hand."""
import sys,pathlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
from verify import check
from toric import rays
n=[2,3,1,3,2,2,1,12]; v=rays(n)
F=lambda a,k:(a-4,k-a); G=lambda a,k:(a-6,k-a)
for (a,k),w,h in (((0,1),4,F),((1,2),6,G),((3,3),6,G),((6,5),6,G)):
    p,q=h(a,k); assert p*v[0][0]+q*v[0][1]+w==a and p*v[1][0]+q*v[1][1]+w==k
    print(('f' if w==4 else 'g'),f's^{a} t^{k}: orders along D0..D9',[p*x+q*y+w for x,y in v])
print('rays in the basis v0,v1:',[(x-y,y) for x,y in v])
for c in (0,2,-1,5,1):
    alg=['su2','so7' if c==1 else 'g2',None,'g2','su2',None,None,'e8']
    m=dict(name=f'c={c}',curves=n,algebras=alg,rays=[list(x) for x in v],f=[[*F(0,1),1]],g=[[*G(1,2),1]]+([[*G(3,3),c]] if c else [])+[[*G(6,5),1]])
    ok,l=check(m); print('c =',c,'VERIFIED' if ok else 'FAILED'); 
    if c in(0,1) or not ok: print('\n'.join(l))
    bad=dict(m,algebras=['su2','g2' if c==1 else 'so7',None,'g2','su2',None,None,'e8']); print('   with the other algebra on D2 (must fail):',check(bad)[0])
