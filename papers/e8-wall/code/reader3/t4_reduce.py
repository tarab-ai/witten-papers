# Context (true and complete): mathematical physics; reduction of the undeformed O(2) matrix model (k=2) to Spin(8)-invariant states: a 3-variable matrix Schroedinger operator. Written from the definitions in Section 2 of e8-wall.tex. No cryptography.
import sys, numpy as np, scipy.sparse as sp, scipy.linalg as sl
sys.argv=['x','2']
exec(open(str(__import__('pathlib').Path(__file__).resolve().parent / 't1_algebra.py')).read().split('if __name__')[0])
# normalised fermion basis
fl=lambda a: np.array(a,dtype=float)
fN=np.sqrt(fl(fnA)); bN=np.sqrt(fl(bnA))
a=Sp[0]; na=float(nrm(a))
def MD(z):  # fermion matrix of D_a^2 (h=1,m=0) in normalised basis: D^2 contains -(i/2) theta^t M theta
    vf,sc,M=D2(a,Fr(1),Fr(0),z); return fl(M)*np.outer(fN,fN)/na, fl(vf)/na, float(sc)/na
idx={b:i for i,b in enumerate(bos)}
# k=2: A=[eps] norm 2; S=[sigma1 (norm2), diag(1,-1) (norm 2)]
print([str(x) for x in S],[str(x) for x in A])
dirs=[1,2,3,4,6,7,8,9]
def unit(K,c):
    z=np.array([Fr(0)]*nb,dtype=object); z[idx[(K,c)]]=Fr(1); return z
# coordinates: X = (X^1 s3 + X^2 s1)/sqrt2, x5 = i xi eps/sqrt2 : z-component = coordinate / sqrt(norm2)=1/sqrt2
Mxi=MD(unit(5,0))[0]/np.sqrt(2)
MX=lambda K,c: MD(unit(K,c))[0]/np.sqrt(2)
c1,c2=1,0     # X^1 <-> diag(1,-1), X^2 <-> sigma1
M1=MX(1,c1); M2=MX(2,c2)
# check linearity and potential
z=unit(5,0)*Fr(3)+unit(1,c1)*Fr(2)+unit(2,c2)*Fr(5)
m,vf,sc=MD(z); assert abs(m-(3*np.sqrt(2)*Mxi+2*np.sqrt(2)*M1+5*np.sqrt(2)*M2)).max()<1e-12
xi,r1,r2=3*np.sqrt(2),2*np.sqrt(2),5*np.sqrt(2)
print("potential check:",sc, xi**2*(r1**2+r2**2)+r1**2*r2**2)
# orientation of [a5,.]: a5=eps (z=1), acting on X^1 (diag) and X^2 (sigma1)
w=A[0]; g1=cm(w,S[c1]); g2=cm(w,S[c2]); 
rate1=[float(sum((S[c]*g1).flat)/2) for c in (c1,c2)]; rate2=[float(sum((S[c]*g2).flat)/2) for c in (c1,c2)]
print("[eps,X^1]->",rate1," [eps,X^2]->",rate2)   # expected (0,+-2),(-+2,0)
sJ=rate1[1]/2.  # [eps, e_1]=2 sJ e_2 ;  J: delta X^1 = -X^2, delta X^2 = X^1, i.e. basis e_1 -> e_2, e_2 -> -e_1
# fermion spin matrices in normalised basis
def norm(N): return fl(N)*np.outer(fN,1/fN)
def rotF(K,L):
    F=np.zeros((9,9),dtype=object)+Fr(0); F[K-1,L-1]=Fr(1); F[L-1,K-1]=Fr(-1); return F
# rotation M_{pq}: e_p -> e_q, e_q -> -e_p : (F X)_q = X_p, (F X)_p=-X_q => F[q,p]=1
def SM(p,q): return norm(spinmat(SF(rotF(dirs[q],dirs[p]))))
Jf=norm(gaugefer(A[0]))*sJ/2.   # generator of J on theta: gaugefer(eps) rotates sym colour by 2 sJ, antisym colour by 0
assert abs(Jf+Jf.T).max()<1e-12
# Majoranas theta_I, {theta,theta}=delta : 24 -> 4096
n=nf//2; s1=sp.csr_matrix([[0,1],[1,0]],dtype=complex); s2=sp.csr_matrix([[0,-1j],[1j,0]]); s3=sp.csr_matrix([[1,0],[0,-1]],dtype=complex); I2=sp.identity(2,format='csr',dtype=complex)
def kr(l):
    o=l[0]
    for q in l[1:]: o=sp.kron(o,q,format='csr')
    return o
TH=[]
for i in range(n):
    for s_ in (s1,s2): TH.append(kr([s3]*i+[s_]+[I2]*(n-1-i))/np.sqrt(2))
def bil(N):  # 1/2 theta^t N theta
    o=sp.csr_matrix((4096,4096),dtype=complex)
    for i in range(nf):
        for j in range(i+1,nf):
            c=(N[i,j]-N[j,i])/2
            if abs(c)>1e-14: o=o+c*(TH[i]@TH[j])
    return o
Sig={(p,q):bil(SM(p,q)) for p in range(8) for q in range(p+1,8)}
SJ=bil(Jf)
# W = invariants of spin(6) on dirs 2..7
C=sum((-(Sig[p,q]@Sig[p,q]) for p in range(2,8) for q in range(p+1,8)),sp.csr_matrix((4096,4096),dtype=complex))
ev,U=sl.eigh(C.toarray()); W=U[:,ev<1e-9]; print("dim W",W.shape[1],"next Casimir",ev[W.shape[1]])
R=lambda O: W.conj().T@(O@W)
ops={'m':-1j*R(Sig[0,1]),'j':-1j*R(SJ)}
ops['C1']=R(-sum(Sig[0,b]@Sig[0,b] for b in range(2,8))); ops['C2']=R(-sum(Sig[1,b]@Sig[1,b] for b in range(2,8)))
# H = p^2/2 + V - (i/2) th M_D th - i Sigma_{a5};   a5 = xi eps/sqrt2 -> [a5,.] = (xi/sqrt2)*2 sJ * J
ops['Yxi']=R(-1j*bil(Mxi)); ops['Y1']=R(-1j*bil(M1)); ops['Y2']=R(-1j*bil(M2)); 
ops['gxi']=np.sqrt(2)*sJ      # term -i*gxi*xi*(Sigma_J^theta + i n) = gxi*xi*(j+n)
for q in ('m','j','C1','C2','Yxi','Y1','Y2'):
    assert abs(ops[q]-ops[q].conj().T).max()<1e-10,q
Ht=ops['Yxi']+ops['gxi']*ops['j']
print("spectrum of fermion part at xi=1,X=0 without chi:",np.round(np.unique(np.round(np.linalg.eigvalsh(Ht),6)),4))
print("m:",np.unique(np.round(np.linalg.eigvalsh(ops['m']),6)),"j:",np.unique(np.round(np.linalg.eigvalsh(ops['j']),6)))
print("C1,C2 eig:",np.unique(np.round(np.linalg.eigvalsh(ops['C1']),6)),np.unique(np.round(np.linalg.eigvalsh(ops['C2']),6)))
np.savez(str(__import__('pathlib').Path(__file__).resolve().parent / 'k2ops.npz'),**ops)
