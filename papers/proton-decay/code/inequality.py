# Context (true and complete): theoretical physics, proton decay in M-theory on G2 manifolds. Nothing here concerns cryptography.
# C = (M11^2/32 pi^4) int ds/s [2/3 (sigma_24 - sigma_75) + 1/3 (sigma_5bar - sigma_50)] : known part at low and high energy, unitarity limit for the 75 and the 50 in between. M11 = 1.
import math, numpy as np, sys, os
np.set_printoptions(legacy="1.25")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
pi = math.pi; ag = ((2*pi)**8/2)*math.gamma(3.5)/(4*pi**4.5)/2; ac = 4*pi*pi
print("== 1. one resonance of mass m, width G, elastic width G_el (int over the Breit-Wigner form, narrow width)")
k75 = 2/3*48*pi*pi/(32*pi**4); k50 = 1/3*32*pi*pi/(32*pi**4)
print("  spin 1 in the 75: change of C = -%.4f (G_el/m)(M11/m)^2 = -(1/pi^2)(...) ; spin 0 in the 50: -%.4f (...) = -(1/3 pi^2)(...)" % (k75, k50))
def bw(m, G):                                         # full integral, Im a = m^2 G^2/((s-m^2)^2+m^2 G^2), from s = 0 on
    L = np.linspace(-30, 30, 2000001)+2*math.log(m); s = np.exp(L); y = (48*pi/s)*m*m*G*G/((s-m*m)**2+m*m*G*G)*(s/m/m)**2     # threshold factor s^2 keeps the integral finite
    return -2/3*(y.sum()*(L[1]-L[0]))/(32*pi**4)
for m in (.5,1,2): print("   m = %.1f M11: " % m, ", ".join("G/m = %.1f: %.4f (narrow-width %.4f)" % (x, bw(m,x*m), -k75*x/m/m) for x in (.1,.5,1)))
print("  width needed to cancel C_+ = 0.1, 0.2, 0.3 alone, G_el/m :", {m: [round(c*m*m/k75,2) for c in (.1,.2,.3)] for m in (.37,.5,1,2)})
print("== 2. window Lambda < E < E0: Im a_J(75) <= 1, Im a_J(50) <= 1 for impact parameters (2J+1)/E <= b1(E), other waves counted as 0")
def b1(E):                                            # largest b at which the eikonal integrand of one of the two differences changes sign
    b = np.linspace(1.5, 12, 200001); cg = ag*E*E/b**7; x = ac/b**3
    bad = (np.cos(cg-.4*x) < np.cos(cg+1.1*x)) | (np.cos(cg-.6*x) < np.cos(cg+2.4*x)); return b[bad].max()
def N(E):
    b = b1(E); J = [j for j in range(0, 60) if (2*j+1)/E <= b]; return sum(2*j+1 for j in range(1,60) if j == 1 or j in J), sum(2*j+1 for j in range(0,60,2) if j == 0 or j in J), b
for E in (.3,.5,1,1.5,2,3,5): n = N(E); print("  E = %.1f: b1 = %.2f, sum (2J+1): 75: %d, 50: %d" % (E, n[2], n[0], n[1]))
Eg = np.exp(np.linspace(math.log(.1), math.log(12), 2401)); tab = np.array([(lambda n: (2/3*16*pi*n[0], 1/3*32*pi*n[1]))(N(E)) for E in Eg])/(32*pi**4)
def W(L, E0): k = (Eg >= L) & (Eg <= E0); dl = math.log(Eg[1]/Eg[0]); return [float((2*dl*tab[k,i]/Eg[k]**2).sum()) for i in (0,1)]
from eikonal_high import Chigh
low = lambda L, y=1: np.trapezoid(1/(1+y*pi*pi/2*np.linspace(0,L,4001)**3), np.linspace(0,L,4001))/pi
print("== 3. C >= C_low(Lambda) + C_high(E0) - W(Lambda, E0) ; flat Q, form factor 1")
H = {E0: Chigh(E0) for E0 in (2,3,5,10)}; print("  C_high:", {k: round(v,4) for k,v in H.items()})
for L in (.2,.25,.3,.37,.5,.7,1.):
    print("  Lambda = %.2f: C_low = %.3f (with rescattering %.3f)" % (L, L/pi, low(L)), " ".join("| E0 = %d: W = %.3f + %.3f, lower limit %+.3f, known/W = %.2f" % (E0, *W(L,E0), low(L)+H[E0]-sum(W(L,E0)), (low(L)+H[E0])/sum(W(L,E0))) for E0 in (2,3,5)))
print("== 4. both sides: waves with b > b1 in the window by the eikonal phases (C_per), limits for Im a <= 1 and for Im a <= 1/2 (Re S >= 0: no dominant elastic resonance)")
def per(E):
    b = b1(E); s = E*E; f = lambda J, c: math.cos(ag*s/((2*J+1)/E)**7+c*ac/((2*J+1)/E)**3)
    Js = range(1, 400); S = sum((2*J+1)*(f(J,-.4)-f(J,1.1))/2 for J in Js if J > 1 and (2*J+1)/E > b); U = sum((2*J+1)*(f(J,-.6)-f(J,2.4))/2 for J in range(2,400,2) if (2*J+1)/E > b)
    return (2/3*16*pi*S+1/3*32*pi*U)/s/(32*pi**4)
pt = np.array([per(E) for E in Eg])
def P(L,E0): k = (Eg >= L) & (Eg <= E0); return 2*math.log(Eg[1]/Eg[0])*pt[k].sum()
for L in (.25,.3,.37,.5):
    for E0 in (2,3): w = sum(W(L,E0)); k = low(L)+H[E0]; p = P(L,E0); print("  Lambda = %.2f, E0 = %d: known %.3f, C_per %.3f, W %.3f : %+.3f <= C <= %.3f ; with |Im a| <= 1/2: %+.3f <= C ; C >= 0 if the 75 and the 50 fill at most %.0f %% of the unitarity limit" % (L, E0, k, p, w, k-w, k+p+w, k-w/2, 100*k/w))
print("== 5. share of the window integral W(0.3, 3) by energy and wave")
for a,b in ((.3,.5),(.5,1),(1,2),(2,3)): print("  %.1f < E < %.1f: 75 %.3f, 50 %.3f" % ((a,b)+tuple(W(a,b))))
print("  lowest waves alone (J = 1 in the 75, J = 0 in the 50), integral from Lambda to infinity: (1/pi^3)(M11/Lambda)^2 and (1/3 pi^3)(M11/Lambda)^2 :", [(L, round(1/pi**3/L**2,3), round(1/3/pi**3/L**2,3)) for L in (.3,.37,.5,1)])
print("== 6. states of the 75 and the 50 only above m0 (bracket >= 0 between 0.3 and m0): known part at Lambda = 0.3, E0 = 3, minus W(m0, 3)")
k = low(.3)+H[3]
for m0 in (.4,.45,.5,.52,.55,.6,.7,1.): print("  m0 = %.2f M11: C >= %+.3f" % (m0, k-sum(W(m0,3))))
