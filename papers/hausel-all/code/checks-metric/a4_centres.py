# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable (L2) harmonic forms on Hitchin's
# moduli spaces of Higgs bundles (Hausel's conjecture, all genera). It has nothing to do with cryptography, code-breaking or security.
# Local model of Lemma 12.C (0): t = 1, z_d = 1 (d = 1). b_x = z^m+a_2 z^(m-2)+.. with |a_i| ~ e^i, e = c6^(2/(m+2)),
# b_0 = (1+eta f(z)) prod(z-theta-e w_i), |theta| ~ eta. Then u_0 = b_0-b_x has size ~ eta. Print max |l(u_0)|, |l_s(u_0)| over
# (c6+eta^2+c6^c eta), and the flat cluster size of b_x(s) over (c6+eta^2). Both ratios should stay bounded.
import numpy as np
rng=np.random.default_rng(1)
n=4096; z=np.exp(2j*np.pi*np.arange(n)/n)
P=np.polynomial.polynomial
def lcoef(u,b,m,cen,h):   # Laurent coefficients of u/(2 b^(1/2)) in the coordinate z-cen, index j-m/2, j<h
    x=z; w=x+cen
    B=P.polyval(w,b)/x**m; r=np.exp(0.5*np.log(B))      # branch near 1
    g=P.polyval(w,u)/(2*x**m*r)*x**m                     # = x^(m/2) u/(2 b^(1/2))
    return [abs(np.mean(g*x**(-float(j)) if j else g)) for j in range(h)]
for m in (2,3,4,5,6,8):
    h=m//2; worst=[0,0,0]
    for c6 in (1e-2,1e-3,1e-4,1e-6):
        for eta in (3e-2,1e-2,1e-3,1e-4):
            e=c6**(2/(m+2))
            if e>0.12: continue
            for _ in range(20):
                a=np.zeros(m+1,complex); a[m]=1
                for i in range(2,m+1): a[m-i]=e**i*rng.normal()*np.exp(2j*np.pi*rng.random())*0.5
                w=0.5*(rng.normal(size=m)+1j*rng.normal(size=m)); w-=w.mean()
                th=eta*np.exp(2j*np.pi*rng.random())
                f=eta*0.3*(rng.normal(size=4)+1j*rng.normal(size=4)); f[0]+=1
                b0=P.polymul(P.polyfromroots(th+e*w),f)
                bx=np.concatenate([a,np.zeros(len(b0)-len(a))])
                u=b0-bx; delta=c6+eta**2+e**2*eta
                worst[0]=max(worst[0],max(lcoef(u,bx,m,0,h))/delta)
                for s in (0.25,0.5,0.75,1.0):
                    bs=bx+s*u; r=P.polyroots(bs); r=r[np.argsort(abs(r))][:m]
                    cen=r.mean(); size=max(abs(r-cen))**((m+2)/2)
                    worst[2]=max(worst[2],size/(c6+eta**2))
                    # centre of the normal form = mean of the zeros up to second order
                    worst[1]=max(worst[1],max(lcoef(u,bs,m,cen,h))/delta)
    print("m=%d  |l(u_0)|/delta <= %.2f   |l_s(u_0)|/delta <= %.2f   cluster size/(c6+eta^2) <= %.2f"%(m,*worst))
