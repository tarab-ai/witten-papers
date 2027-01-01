# Theorem 3.6: exact proof (Sturm sequences, rational numbers) that the function in flat7_function.txt satisfies Corollary 3.2.
# f(x)=e^{-t/2} sum c_k L_k^{5/2}(t), fhat(x)=e^{-t/2} sum (-1)^k c_k L_k^{5/2}(t), t=2 pi |x|^2; f<0 for t>=t_r, fhat>0 everywhere.
import ast, os
from fractions import Fraction as Q
from mpmath import mp, mpf, iv
L=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'flat7_function.txt')).read().split('\n')
tr=Q(L[0].split('t_r = ')[1]); c=[Q(v) for v in ast.literal_eval(L[1][4:])]; d=len(c)-1
lag=[[Q(1)],[Q(7,2),Q(-1)]]
for k in range(1,d):
    a=[Q(0)]*(k+2)
    for i,v in enumerate(lag[k]): a[i]+=(2*k+1+Q(5,2))*v; a[i+1]-=v
    for i,v in enumerate(lag[k-1]): a[i]-=(k+Q(5,2))*v
    lag.append([v/(k+1) for v in a])
comb=lambda s:[sum((s[k]*lag[k][i] for k in range(i,d+1)),Q(0)) for i in range(d+1)]
p=comb(c); q=comb([(-1)**k*v for k,v in enumerate(c)])
def ev(P,x):
    r=Q(0)
    for v in reversed(P): r=r*x+v
    return r
def rem(A,B):
    A=A[:]
    while len(A)>=len(B):
        f=A[-1]/B[-1]; s=len(A)-len(B)
        for i,v in enumerate(B): A[s+i]-=f*v
        A.pop()
        while A and A[-1]==0: A.pop()
    return A
def sturm(P):
    S=[P,[i*v for i,v in enumerate(P)][1:]]
    while len(S[-1])>1:
        r=rem(S[-2],S[-1])
        if not r: break
        m=max(abs(v) for v in r); S.append([-v/m for v in r])
    return S
def changes(vals):
    s=[v>0 for v in vals if v!=0]; return sum(x!=y for x,y in zip(s,s[1:]))
def roots(P,a):  # number of distinct real roots in (a,infinity)
    S=sturm(P); assert len(S[-1])==1
    return changes([ev(T,a) for T in S])-changes([T[-1] for T in S])
print("degree",d,"t_r =",tr)
print("roots of p in (t_r,inf):",roots(p,tr)," p(t_r)<0:",ev(p,tr)<0," leading coefficient<0:",p[-1]<0)
print("roots of q in (0,inf):",roots(q,Q(0))," q(0)>0:",q[0]>0," leading coefficient>0:",q[-1]>0)
iv.dps=30; I=lambda x: iv.mpf(x.numerator)/x.denominator
m=2*iv.pi*iv.sqrt(I(tr)/(2*iv.pi))*iv.exp(iv.log(I(p[0]/q[0]))/7)
print("m <=",m," below 8.5825:",m.b<mpf('8.5825'))
