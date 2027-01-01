# Context (true and complete): triangulated Riemann surfaces for numerical solutions of geometric partial differential equations (pure mathematics). Nothing to do with cryptography or security.
"""Closed surfaces C as double covers of a flat torus E = C/(Z w1 + Z w2), branched over an even number of points P_j: genus 1 + len(P)/2.
omega = ds is a holomorphic 1-form on C with a simple zero over every P_j (cone angle 4 pi); zeta = (2(s-P_j))^(1/2) is a coordinate there. The mesh is uniform in zeta on the disc
|zeta|^2 <= r about each P_j, and graded in s outside. Every triangle has its own chart: chart[t] = j (coordinate zeta) or -1 (coordinate s); Z[t] are its corners in the chart."""
import numpy as np
from scipy.spatial import Delaunay, cKDTree
class Surface:
    def __init__(S,w1,w2,P,r,nr,cuts,hmax=4.,smooth=40):
        """nr: number of rings in the disc |zeta|^2<=r (mesh size sqrt(r)/nr in zeta). cuts: pairs (i,j), the sheets are exchanged along the straight segments P_i P_j.
        hmax: largest mesh size in s, as a multiple of sqrt(r)/nr. S_j, the boundary circle of the disc j, consists of edges."""
        S.w1,S.w2,S.P,S.r,S.nr=complex(w1),complex(w2),np.array(P,complex),float(r),int(nr); S.J=len(P); S.hz=np.sqrt(r)/nr; S.tau=S.w2/S.w1; S.cuts=[(S.P[i],S.P[j]) for i,j in cuts]; S.hmax=hmax*S.hz
        if S.tau.imag<=0: raise ValueError("w2/w1 needs a positive imaginary part")
        if S.J%2 or sorted(sum(map(list,cuts),[]))!=list(range(S.J)): raise ValueError("every branch point has to be the end of exactly one cut")
        S.near=[a*S.w1+b*S.w2 for a in(-1,0,1) for b in(-1,0,1)]
        gap=min(S.dist(S.P[i:i+1],S.P[j])[0] for i in range(S.J) for j in range(i))
        if gap<=1.02*r: raise ValueError("the discs of radius r/2 = %.3f meet, distance of the points %.3f"%(r/2,gap))
        S._outer(smooth); S._cover(); S._discs(); S._finish()
    # the torus
    def coords(S,s): d=np.imag(np.conj(S.w1)*S.w2); return np.imag(np.conj(s)*S.w2)/d, np.imag(np.conj(S.w1)*s)/d
    def reduce(S,s): x,y=S.coords(s); return s-np.floor(x+1e-12)*S.w1-np.floor(y+1e-12)*S.w2
    def dist(S,s,p): return np.min([abs(s-p-t) for t in S.near+[2*S.w1,-2*S.w1,2*S.w2,-2*S.w2]],axis=0)
    def zetaW(S,s):
        """(log theta_1)'(s): simple poles with residue 1 at the lattice points; sum b_j zetaW(s-P_j) is elliptic if sum b_j = 0"""
        x,y=S.coords(s); k=np.round(y); v=np.pi*(s-k*S.w2)/S.w1; q=np.exp(2j*np.pi*S.tau); R=np.cos(v)/np.sin(v); n=1
        while n<200 and (n==1 or abs(q)**(n/2)>1e-18): R=R+4*q**n/(1-q**n)*np.sin(2*n*v); n+=1
        return np.pi/S.w1*(R-2j*k)
    # the mesh outside the discs, on the torus
    def _outer(S,smooth):
        rc=S.r/2; nr=S.nr; m=3*nr; ring=np.concatenate([p+rc*np.exp(2j*np.pi*np.arange(m)/m) for p in S.P]); S.nring=nR=len(ring); pts=[]; h0=lambda R: min(np.sqrt(2*R)*S.hz,S.hmax)
        for j,p in enumerate(S.P):
            R=rc; h=h0(rc); k=0
            while R<abs(S.w1)+abs(S.w2):
                h=h0(R) if R<2.5 else min(h*1.12,S.hmax); R+=.9*h; n=max(6,int(2*np.pi*R/h)); s=p+R*np.exp(2j*np.pi*(np.arange(n)+.5*((k*.618)%1))/n); k+=1; keep=abs(S.dist(s,p)-R)<1e-9
                for i,q in enumerate(S.P):
                    if i!=j: keep&=S.dist(s,q)>R+(1e-9 if i<j else -1e-9)+.35*h
                if not keep.any() and R>3*rc+4: break
                pts.append(S.reduce(s[keep]))
        free=np.concatenate(pts); dP=np.min([S.dist(free,p) for p in S.P],axis=0); L=.6*np.minimum(np.sqrt(2*dP)*S.hz,S.hmax)   # thinning: points nearer to a P_j come first
        o=np.argsort(dP,kind='stable'); free=free[o]; L=L[o]; N=len(free); al=np.concatenate([free+t for t in S.near]); tr=cKDTree(np.c_[al.real,al.imag]); ok=np.zeros(N,bool)
        for i,nb in enumerate(tr.query_ball_point(np.c_[free.real,free.imag],L)): nb=np.array(nb)%N; ok[i]=not ok[nb[nb!=i]].any()
        free=free[ok]; base0=S.reduce(ring)
        def images(b,marg):
            x,y=S.coords(b); d=abs(np.imag(np.conj(S.w1)*S.w2)); mx,my=marg*abs(S.w2)/d,marg*abs(S.w1)/d; I=[np.arange(len(b))]; Q=[b]
            for a in(-1,0,1):
                for c in(-1,0,1):
                    if a or c: q=(x+a>-mx)&(x+a<1+mx)&(y+c>-my)&(y+c<1+my); I.append(np.where(q)[0]); Q.append(b[q]+a*S.w1+c*S.w2)
            return np.concatenate(I),np.concatenate(Q)
        def tri(free):
            b=np.concatenate([base0,free]); I,Q=images(b,max(4*S.hmax,2.2*rc)); T=Delaunay(np.c_[Q.real,Q.imag]).simplices; c=Q[T].mean(1); x,y=S.coords(c); q=(x>=-1e-12)&(x<1-1e-12)&(y>=-1e-12)&(y<1-1e-12); T=T[q]; idx=I[T]
            ins=(idx<nR).all(1)&(idx[:,0]//m==idx[:,1]//m)&(idx[:,0]//m==idx[:,2]//m); return b,idx[~ins],Q[T[~ins]]
        for it in range(max(1,smooth//4)):                       # Laplacian smoothing, a new triangulation after every four steps
            b,T,z=tri(free); n=len(b); u=b.copy(); e0=[(z[:,y]-z[:,x])-(b[T[:,y]]-b[T[:,x]]) for x,y in((0,1),(1,2),(2,0))]   # lattice vectors along the edges
            e0=[np.round(S.coords(v)[0])*S.w1+np.round(S.coords(v)[1])*S.w2 for v in e0]; cnt=np.maximum(np.bincount(T.ravel(),minlength=n)*2,1)
            for _ in range(4):
                acc=np.zeros(n,complex)
                for (x,y),v in zip(((0,1),(1,2),(2,0)),e0):
                    d=u[T[:,y]]+v-u[T[:,x]]
                    for a,sg in((T[:,x],1),(T[:,y],-1)): acc+=np.bincount(a,sg*d.real,n)+1j*np.bincount(a,sg*d.imag,n)
                u[nR:]+=.6*(acc/cnt)[nR:]
            free=S.reduce(u[nR:])
        S.base,T,z=tri(free); ar=np.imag(np.conj(z[:,1]-z[:,0])*(z[:,2]-z[:,0])); f=ar<0; T[f]=T[f][:,[0,2,1]]; z[f]=z[f][:,[0,2,1]]; S.N=len(S.base); S.Tb,S.zb=T,z
    def crossings(S,z0,z1):
        """parity of the number of cuts which the segments z0 z1 cross"""
        c=np.zeros(np.shape(z0),int)
        for A,B in S.cuts:
            for a in range(-2,3):
                for b in range(-2,3):
                    t=a*S.w1+b*S.w2; d=B-A; a0=np.imag(np.conj(d)*(z0-A-t)); a1=np.imag(np.conj(d)*(z1-A-t)); q=(a0>0)!=(a1>0)
                    if not np.any(q): continue
                    e=z1-z0; b0=np.imag(np.conj(e)*(A+t-z0)); b1=np.imag(np.conj(e)*(B+t-z0)); c+=q&((b0>0)!=(b1>0))
        return c%2
    def _cover(S):
        N,T,z=S.N,S.Tb,S.zb; s1=S.crossings(z[:,0],z[:,1]); s2=S.crossings(z[:,0],z[:,2]); assert not((s1+s2+S.crossings(z[:,1],z[:,2]))%2).any(),"a cut ends in a triangle"
        S.outT=np.concatenate([np.c_[T[:,0]+N*h,T[:,1]+N*((h+s1)%2),T[:,2]+N*((h+s2)%2)] for h in(0,1)]); S.outZ=np.concatenate([z,z]); S.nout=2*N; S.sbase=np.concatenate([S.base,S.base])
    def _discs(S):
        nr,N,m=S.nr,S.N,3*S.nr; start=np.r_[0,1+3*np.arange(nr+1)*np.arange(1,nr+2)][:nr+1]; dn=np.concatenate([[0j]]+[np.sqrt(S.r)*i/nr*np.exp(2j*np.pi*np.arange(6*i)/(6*i)) for i in range(1,nr+1)]); D=[(0,1+k,1+(k+1)%6) for k in range(6)]
        for i in range(1,nr):
            for c in range(6):
                k=np.arange(i+1); a=start[i+1]+(c*(i+1)+k)%(6*(i+1)); b=start[i+1]+(c*(i+1)+k+1)%(6*(i+1)); q=start[i]+(c*i+k)%(6*i); D+=list(zip(q,a,b)); k=k[:-1]; D+=list(zip(q[:-1],b[:-1],start[i]+(c*i+k+1)%(6*i)))
        D=np.array(D); S.dn=dn; S.nin=nin=int(start[nr]); n=S.nout; S.disc=[]; S.home=np.full(n,-1); S.zeta=np.zeros(n,complex); Tl=[S.outT]; Zl=[S.outZ]; ch=[np.full(len(S.outT),-1)]
        for j in range(S.J):
            g=np.zeros(len(dn),int); g[:nin]=n+np.arange(nin); n+=nin; q=S.P[j]+S.r/2*np.exp(2j*np.pi*np.arange(m)/m); fl=S.crossings(q,np.roll(q,-1)); k=np.arange(6*nr); sh=np.r_[0,np.cumsum(fl[k%m])]%2
            assert sh[-1]==0 and fl.sum()%2==1; g[nin:]=m*j+k%m+N*sh[:-1]; S.disc.append(g); S.home[g[nin:]]=j; S.zeta[g[nin:]]=dn[nin:]; Tl.append(g[D]); Zl.append(dn[D]); ch.append(np.full(len(D),j))
        S.home=np.concatenate([S.home]+[np.full(nin,j) for j in range(S.J)]); S.zeta=np.concatenate([S.zeta]+[dn[:nin]]*S.J); S.n=n; S.T=np.concatenate(Tl); S.Z=np.concatenate(Zl); S.chart=np.concatenate(ch)
    def _finish(S):
        Z=S.Z; S.area=np.imag(np.conj(Z[:,1]-Z[:,0])*(Z[:,2]-Z[:,0]))/2; assert (S.area>0).all()
        E=np.stack([Z[:,2]-Z[:,1],Z[:,0]-Z[:,2],Z[:,1]-Z[:,0]],1); S.dz=-1j*np.conj(E)/(4*S.area[:,None]); S.dzb=np.conj(S.dz)      # d_z and d_zbar of the three hat functions
        ed=np.sort(np.concatenate([S.T[:,[0,1]],S.T[:,[1,2]],S.T[:,[2,0]]]),1).astype(np.int64); u,c=np.unique(ed[:,0]*S.n+ed[:,1],return_counts=True); S.euler=S.n-len(u)+len(S.T)
        if (c!=2).any() or S.euler!=-S.J: raise ArithmeticError("the triangulation is not a closed surface of genus %d (Euler number %d, %d bad edges); try another value of smooth or nr"%(1+S.J//2,S.euler,(c!=2).sum()))
        S.genus=1+S.J//2; S.minangle=np.degrees(min(np.angle((Z[:,(k+1)%3]-Z[:,k]).conj()*(Z[:,(k+2)%3]-Z[:,k])).min() for k in range(3)))
    def ring(S,j): return S.disc[j][S.nin:]                      # nodes on the circle S_j, counterclockwise in zeta
    def partition(S):
        """soft partition of unity chi[j], one function for each P_j, at the nodes: 1 on the disc j, 0 on the other discs, exponentially small slope far away (Lemma l:soft of hausel-all)"""
        R=np.array([S.dist(S.sbase,p) for p in S.P]); c0=np.exp(-(R-R.min(0))); c0/=c0.sum(0); eta=np.clip((S.r-R)/(S.r/2),0,1); f=np.zeros((S.J,S.n)); f[:,:S.nout]=(1-eta.sum(0))*c0+eta
        for j in range(S.J): f[j,S.disc[j][:S.nin]]=1.
        return f
