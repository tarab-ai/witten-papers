# Context (true and complete): mathematical physics; exact check of the supersymmetry algebra and of Lemma 2.1 of e8-wall.tex on the full O(k) model. No cryptography.
import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / '.'))
from model import *
import random
random.seed(5)
k=int(sys.argv[1]) if len(sys.argv)>1 else 3
A,S=color(k)
# bosons: list of (K, colour index); K=5 -> A, else S.  fermions: (spinor component in eigenbasis of G5). G5 is antisym? choose projector onto G5=+-1 : use integer eigenvectors
G5=G[4]; I16=np.eye(16,dtype=int)
def intbasis(P):  # orthogonal integer basis of image of projector 2P (entries 0,+-1,..)
    vs=[]
    for c in P.T:
        v=np.array([Fr(int(x)) for x in c],dtype=object)
        for u in vs: v=v-u*(sum(u*v)/sum(u*u))
        if any(x!=0 for x in v): vs.append(v)
    return vs
Sp=intbasis(I16+G5); Sm=intbasis(I16-G5)
assert len(Sp)==8==len(Sm)
nrm=lambda v: sum(x*x for x in v.flat)
bos=[(5,c) for c in range(len(A))]+[(K,c) for K in range(1,10) if K!=5 for c in range(len(S))]
bn=[nrm(A[c]) if K==5 else nrm(S[c]) for K,c in bos]
fer=[('A',s,c) for s in range(8) for c in range(len(A))]+[('S',s,c) for s in range(8) for c in range(len(S))]
fn=[nrm(Sp[s])*nrm(A[c]) if t=='A' else nrm(Sm[s])*nrm(S[c]) for t,s,c in fer]
nb,nf=len(bos),len(fer)
print("k",k,"bosons",nb,"fermions",nf)
Gf=[g.astype(object) for g in G]
def cm(a,b): return a.dot(b)-b.dot(a)
# A general element of fermion space: 16 x k x k tensor pair (R: real sym part coefficient, Im: i*antisym). store as arr[16][k,k] real with understanding: comps in Sp have antisym (times i), comps in Sm symmetric.
def comp(tR,tI):
    """components wrt fer basis of vector tR (real part) + i tI (imag part), 16xkxk; checks it lies in the space"""
    out=[]
    for t,s,c in fer:
        if t=='A': out.append(sum((Sp[s][:,None,None]*A[c][None]*tI).flat)/ (nrm(Sp[s])*nrm(A[c])))
        else: out.append(sum((Sm[s][:,None,None]*S[c][None]*tR).flat)/(nrm(Sm[s])*nrm(S[c])))
    out=np.array(out,dtype=object)
    # check
    rR=np.zeros((16,k,k),dtype=object)+Fr(0); rI=rR.copy()
    for x,(t,s,c) in zip(out,fer):
        if x==0: continue
        if t=='A': rI=rI+x*Sp[s][:,None,None]*A[c][None]
        else: rR=rR+x*Sm[s][:,None,None]*S[c][None]
    assert (rR==tR).all() and (rI==tI).all(), "not in space"
    return out
Z0=lambda: np.zeros((16,k,k),dtype=object)+Fr(0)
def unpack(z):
    a5=sum((z[i]*A[c] for i,(K,c) in enumerate(bos) if K==5),np.zeros((k,k),dtype=object)+Fr(0))
    X={K:sum((z[i]*S[c] for i,(KK,c) in enumerate(bos) if KK==K),np.zeros((k,k),dtype=object)+Fr(0)) for K in range(1,10) if K!=5}
    return a5,X
def lin(coeff,z):
    """sum_K coeff[K](16-vector) x z_K : returns comps"""
    a5,X=unpack(z); R=Z0(); I=Z0()
    for K,v in coeff.items():
        if K==5: I=I+v[:,None,None]*a5[None]
        else: R=R+v[:,None,None]*X[K][None]
    # a coefficient could be of wrong chirality: comp asserts
    return comp(R,I)
def Bvec(a,z):
    # B_a = 1/2 sum G_K G_L a (-i)[z_K,z_L] ; z5=i a5
    a5,X=unpack(z); R=Z0(); I=Z0(); Ks=list(X)
    for i,K in enumerate(Ks):
        for L in Ks[i+1:]:
            c=cm(X[K],X[L])       # real antisym; (-i)*c = i*(-c)
            I=I+Gf[K-1].dot(Gf[L-1].dot(a))[:,None,None]*(-c)[None]
    for K in Ks:
        c=cm(a5,X[K])             # (-i)[i a5, X] = [a5,X]
        R=R+Gf[4].dot(Gf[K-1].dot(a))[:,None,None]*c[None]
    return comp(R,I)
T=Gf[4].dot(Gf[7]).dot(Gf[8]); s={1:Fr(-1),2:Fr(-1),3:Fr(-1),4:Fr(-1),5:Fr(2),6:Fr(1,2),7:Fr(1,2),8:Fr(1,2),9:Fr(1,2)}
def Ecoef(a): return {K:Gf[K-1].dot(a) for K in range(1,10)}
def Lcoef(a): return {K:s[K]*Gf[K-1].dot(T.dot(a)) for K in range(1,10)}
def matE(coef):
    # matrix M_{I j}: comps of coefficient map applied to basis vector j
    M=[]
    for j in range(nb):
        z=np.array([Fr(0)]*nb,dtype=object); z[j]=Fr(1); M.append(lin(coef,z))
    return np.array(M,dtype=object).T
def jac(fun,z):  # exact derivative of polynomial map of degree<=2: (f(z+e)-f(z-e))/2
    J=[]
    for j in range(nb):
        e=np.array([Fr(0)]*nb,dtype=object); e[j]=Fr(1); J.append((fun(z+e)-fun(z-e))/2)
    return np.array(J,dtype=object).T
bnA=np.array(bn,dtype=object); fnA=np.array(fn,dtype=object)
# D = sum_I theta_I fn_I W_I with {theta_I,theta_J}=delta/fn ; W_I = comps of E p, where p = sum_j p_j e_j/bn_j  (canonical p_j)
def D2(a,h,m,z,Lc=None):
    """returns (vector field v^j (coefficient of p_j) , scalar, antisym fermion matrix M (comps: -i/2 theta_I f_I M_IJ f_J theta_J))"""
    E=matE(Ecoef(a)); Lm=matE(Lc if Lc else Lcoef(a))
    V=lambda zz: -h*Bvec(a,zz)+m*Lm.dot(zz)
    v=V(z); JV=jac(V,z)
    # metric check E^t f E = |a|^2 b
    X=(E.T*fnA).dot(E); assert all(X[i,j]==(bnA[i]*nrm(a) if i==j else 0) for i in range(nb) for j in range(nb))
    vf=(E.T*fnA).dot(v)/bnA      # coefficient of p_j
    sc=sum(fnA*v*v)/2
    EdV=(E/bnA).dot(JV.T)        # E_{Ij} d_j V_J
    return vf,sc,EdV-EdV.T
def rand(lo=-3,hi=3): return np.array([Fr(random.randint(lo,hi)) for _ in range(nb)],dtype=object)
# generators: rotation F (9x9 antisym with no 5 components) and gauge w
def rotvf(F,z):
    out=np.array([Fr(0)]*nb,dtype=object); idx={b:i for i,b in enumerate(bos)}
    for i,(K,c) in enumerate(bos):
        for L in range(1,10):
            if F[K-1,L-1]!=0: out[i]+=F[K-1,L-1]*z[idx[(L,c)]]
    return out
def spinmat(M16):  # action on fermion comps of spinor matrix M16 commuting with G5
    cols=[]
    for t,s_,c in fer:
        v=M16.dot(Sp[s_] if t=='A' else Sm[s_]); tR=Z0(); tI=Z0()
        if t=='A': tI=v[:,None,None]*A[c][None]
        else: tR=v[:,None,None]*S[c][None]
        cols.append(comp(tR,tI))
    return np.array(cols,dtype=object).T
def SF(F):
    M=np.zeros((16,16),dtype=object)+Fr(0)
    for K in range(9):
        for L in range(9):
            if F[K,L]!=0: M=M+Fr(1,4)*F[K,L]*Gf[K].dot(Gf[L])
    return M
def gaugevf(w,z):  # delta z = [w,z], w real antisym
    a5,X=unpack(z); out=[]
    for K,c in bos:
        if K==5: out.append(sum((A[c]*cm(w,a5)).flat)/nrm(A[c]))
        else: out.append(sum((S[c]*cm(w,X[K])).flat)/nrm(S[c]))
    return np.array(out,dtype=object)
def gaugefer(w):
    cols=[]
    for t,s_,c in fer:
        tR=Z0(); tI=Z0()
        if t=='A': tI=Sp[s_][:,None,None]*cm(w,A[c])[None]
        else: tR=Sm[s_][:,None,None]*cm(w,S[c])[None]
        cols.append(comp(tR,tI))
    return np.array(cols,dtype=object).T
# spin term of generator with fermion action N (theta -> N theta): J = p.(vf) - (i/2) theta^t f N theta ; compare with -(i/2)... :
# D^2 contains sum_{I<J} th_I f_I f_J th_J [W_I,W_J] = -(i/2) sum th_I f_I (EdV-EdV^t)_IJ f_J th_J
def fm(N): # matrix M with f_I M_IJ f_J = f_I N_IJ
    return N/fnA
P4=None
G6789=Gf[5].dot(Gf[6]).dot(Gf[7]).dot(Gf[8])
S4=[v for v in intbasis((I16+G5).dot(I16+Gm(6,7,8,9)))]; assert len(S4)==4
if __name__=="__main__":
    # rescale to compare: vectors a have norm^2 na
    z=rand(); h=Fr(2); 
    # (A) m=0: D_a^2/|a|^2 = H(h,0)+h x5.G : same for all a in S (8 of them + random combination)
    ref=None
    tests=Sp+[sum((Fr(random.randint(-2,2))*v for v in Sp),np.array([Fr(0)]*16,dtype=object))]
    for a in tests:
        na=nrm(a); vf,sc,M=D2(a,h,Fr(0),z)
        cur=(vf/na,sc/na,M/na)
        if ref is None: ref=cur
        assert all((np.array(x)==np.array(y)).all() for x,y in zip(cur,ref))
    a5,X=unpack(z); w=a5
    # gauge direction: E^t V = c h [a5,z]
    g=gaugevf(w,z); cs={ref[0][j]/g[j] for j in range(nb) if g[j]!=0}; assert all(ref[0][j]==0 for j in range(nb) if g[j]==0)
    print("(A) eight squares equal at m=0; first-order part = c*[a5,z], c/h =",{c/h for c in cs})
    c=list(cs)[0]
    H0f=ref[2]-c*fm(gaugefer(w))   # fermion matrix of H(h,0) after removing gauge generator
    # (B) m != 0, a in S4
    m=Fr(3); J12=np.zeros((9,9),dtype=object)+Fr(0)
    H=None; rots=[]
    for a in S4+[S4[0]+2*S4[1]]:
        na=nrm(a); vf,sc,M=D2(a,h,m,z)
        rot=np.zeros((9,9),dtype=object)+Fr(0)
        for K in range(9):
            for L in range(9): rot[K,L]=s[L+1]*sum(Gf[K].dot(a)*Gf[L].dot(T.dot(a)))/na
        assert (rot==-rot.T).all()
        assert (vf/na==c*g+m*rotvf(rot,z)).all()
        Mf=M/na-c*fm(gaugefer(w))-m*fm(spinmat(SF(rot)))
        # sign convention of spin action: try both
        Mf2=M/na-c*fm(gaugefer(w))+m*fm(spinmat(SF(rot)))
        rots.append(rot)
        cur=(sc/na,Mf); cur2=(sc/na,Mf2)
        if H is None: H=(cur,cur2)
        ok1=cur[0]==H[0][0] and (cur[1]==H[0][1]).all(); ok2=(cur2[1]==H[1][1]).all()
        print("(B) D_a^2-mJ(R(a))-gauge independent of a (spin sign +/-):",ok1,ok2, "scalar equal:",sc/na==H[0][0])
    for r in rots[:4]:
        print("   R(a) nonzero entries:",[(i+1,j+1,str(r[i,j])) for i in range(9) for j in range(i+1,9) if r[i,j]!=0])
    # scalar potential formula 1/2 h^2 sum_{K<L}|[z,z]|^2 + ... + 1/2 m^2|sz|^2 at order m^2
    a=S4[0]; na=nrm(a); sz=sum(bnA[i]*(s[K]*z[i])**2 for i,(K,c_) in enumerate(bos))
    assert D2(a,Fr(0),m,z)[1]/na==m*m*sz/2
    quart=sum(sum((cm(X[K],X[L])**2).flat) for K in X for L in X if K<L)+sum(sum((cm(a5,X[K])**2).flat) for K in X)
    assert D2(a,h,Fr(0),z)[1]/na==h*h*quart/2
    print("(C) U at m=0 is h^2/2 sum_{K<L}|[z_K,z_L]|^2, at h=0 is m^2|sz|^2/2")
