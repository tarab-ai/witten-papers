# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on Hitchin's
# moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.
# deep-q.md, Section 6: distribution of rho_1/t (least |omega|-distance of two zeros of omega) near omega_x with a multiple zero.
# Genus 3: smooth plane quartic f(x,z)+y*cubic(x,y,z)+..., omega_l = l dx/F_y, l a linear form; omega_x: l = y, zeros = roots of f:
#   f = x^2(x-1)(x+1.3) pattern (4,2,2); x^2(x-1)^2 (4,4); x^3(x-1) (6,2); x^4 (8).  l = y+a x+b (scaling of l left out: n-1 = 2).
# Genus 2, pattern (4): y^2 = x*quintic..., a zero of order 2 of omega = (x) dx/y at the branch point x = 0: omega = (x-e)dx/y.
import numpy as np
rng=np.random.default_rng(3)
fs={"(4,2,2)":np.poly([0,0,1,-1.3]),"(4,4)":np.poly([0,0,1,1]),"(6,2)":np.poly([0,0,0,1]),"(8)":np.poly([0,0,0,0])}
co=rng.normal(size=10)+1j*rng.normal(size=10); co[0]+=4      # cubic c(x,y), chart z=1; constant term made large
mon=[(i,j) for i in range(4) for j in range(4-i)]
def cub(x,y): return sum(c*x**i*y**j for c,(i,j) in zip(co,mon))
def cuby(x,y): return sum(c*j*x**i*y**(j-1) for c,(i,j) in zip(co,mon) if j)
gl,gw=np.polynomial.legendre.leggauss(24); gl=(gl+1)/2; gw=gw/2
def rho(f,a,b):
    # zeros: F(x,-a x-b)=0, F = f(x)+y c(x,y); polynomial of degree 4 in x
    P=np.poly1d(f.astype(complex)); yy=np.poly1d([-a,-b]); X=np.poly1d([1,0])
    for c,(i,j) in zip(co,mon): P=P+complex(c)*(X**i)*(yy**(j+1))
    r=P.roots; best=np.inf
    for i in range(4):
        for j in range(i):
            if abs(r[i]-r[j])>0.35: continue
            x=r[j]+(r[i]-r[j])*gl; y=-a*x-b            # start value; Newton for y(x) near 0 on the curve
            for _ in range(30):
                F=np.polyval(f,x)+y*cub(x,y); Fy=cub(x,y)+y*cuby(x,y); y=y-F/Fy
            Fy=cub(x,y)+y*cuby(x,y)
            best=min(best,abs(r[i]-r[j])*np.sum(gw*abs((y+a*x+b)/Fy)))
    return best if best<np.inf else 1.0
def ball(n,dim):
    v=rng.normal(size=(n,2*dim)); v*=(rng.random(n)**(1/(2*dim))/np.linalg.norm(v,axis=1))[:,None]
    return v[:,:dim]+1j*v[:,dim:]
print("columns: size r'/t of the ball about omega_x; quantiles of rho_1/t at 1/2, 1e-1, 1e-2; slope c between 1e-2 and 1e-1 (measure ~ lam^c);")
print("         mean of (t/rho_1)^0.1 and the same as a power of t/r': log(mean)/(0.1 log(t/r'))")
N=3000
print('(pairs of zeros with coordinate distance > 0.35 are not measured, value 1; so only rows with r\'/t <= 1e-2 are shown)')
for name,f in fs.items():
    for s in (1e-2,1e-3,1e-4):
        ab=s*ball(N,2); d=np.array([rho(f,a,b) for a,b in ab]); q=np.quantile(d,[.5,.1,.01]); m=np.mean(d**-.1)
        print("genus 3 %-8s r'/t=%.0e  %.2e %.2e %.2e  c=%.2f  mean %.2f  power %.2f"%(name,s,*q,1/np.log10(q[1]/q[2]),m,np.log(m)/(.1*np.log(1/s))))
# (8): balls about the tangent line of the quartic at a nearby point x0 (a wall of the discriminant: one double zero, pattern (4,2,2))
f=fs["(8)"]; x0=0.3; y0=0
for _ in range(50): y0=y0-(np.polyval(f,x0)+y0*cub(x0,y0))/(cub(x0,y0)+y0*cuby(x0,y0))
h=1e-6
def Fv(x,y): return np.polyval(f,x)+y*cub(x,y)
sl=-((Fv(x0+h,y0)-Fv(x0-h,y0))/(2*h))/(cub(x0,y0)+y0*cuby(x0,y0))
for s in (1e-2,1e-3,1e-4):
    ab=s*ball(N,2)+np.array([-sl,-(y0-sl*x0)]); d=np.array([rho(f,a,b) for a,b in ab]); q=np.quantile(d,[.5,.1,.01]); m=np.mean(d**-.1)
    print("genus 3 (8), about the tangent line at x0=0.3, r'/t=%.0e  %.2e %.2e %.2e  c=%.2f  mean %.2f  power %.2f"%(s,*q,1/np.log10(q[1]/q[2]),m,np.log(m)/(.1*np.log(1/s))))
# genus 2: omega=(x-e)dx/y, y^2=x p(x); in u=sqrt(x): 2(u^2-e)du/sqrt(p): zeros u=+-sqrt(e)
p=np.poly([1,-1,.7j,-1.4])
for s in (1e-1,1e-2,1e-3,1e-4):
    e=s*ball(N,1)[:,0]; u=np.sqrt(e)[:,None]*(2*gl-1)[None,:]
    d=2*abs(np.sqrt(e))*np.sum(gw*abs(2*(u**2-e[:,None])/np.sqrt(np.polyval(p,u**2)+0j)),axis=1); q=np.quantile(d,[.5,.1,.01])
    print("genus 2 (4)      r'/t=%.0e  %.2e %.2e %.2e  c=%.2f (expected 4/3)  rho_1/(t |e|^1.5) between %.2f and %.2f"%(s,*q,1/np.log10(q[1]/q[2]),(d/abs(e)**1.5).min(),(d/abs(e)**1.5).max()))
