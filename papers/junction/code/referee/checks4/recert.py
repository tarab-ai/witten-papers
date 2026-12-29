# Context (true and complete): pure mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). It has nothing to do with cryptography, code-breaking or security.
"""The author's certificate mid_cert.py (unchanged copy of 27 Dec 2026, sha1 1e22e03c) with two repairs in certify():
 SYM: the coefficients P^{ab} of the second-order part are replaced by (P^{ab} + (P^{ba})^T)/2 before the blocks are assembled. The author's block (|k|<=K1, K1<|k|<=K2) uses P^{ab} as it is;
      the cross term 2 B(p,h) of a quadratic form needs the symmetrised coefficients.
 TAIL: for a sum h of high modes the first-order term is <= t1 |grad h||h|, and |grad h||h| >= sum |k||h_k|^2 (Cauchy-Schwarz), so the author's diagonal lower bound
      sum (t2 N - t1 sqrt N - t0)|h_k|^2 does not follow. Correct: t1|grad h||h| <= (t1/2)(|grad h|^2/s + s|h|^2) with s = sqrt(N1): sum ((t2 - t1/(2s))N - t1 s/2 - t0)|h_k|^2.
usage: MODE=both|sym|tail|none  PT=4 DK=.. recert.py first last cells M K1 KZ data [list of elements a:b:c...]"""
import os,sys
R=str(__import__('pathlib').Path(__file__).resolve().parents[2] / 'existence') + '/'; sys.path.insert(0,R)
import inspect,re
import mid_cert as mc
MODE=os.environ.get('MODE','both'); src=inspect.getsource(mc.certify)
def rep(s,a,b): assert s.count(a)==1,(a,s.count(a)); return s.replace(a,b)
if MODE in ('both','sym'): src=rep(src,"    K1,K2=L.K,R.K\n","    K1,K2=L.K,R.K\n    P=[[(P[a_][c_]+P[c_][a_].T).scale(.5) for c_ in (0,1)] for a_ in (0,1)]\n")
if MODE in ('both','tail'):
    src=rep(src,"tail=lambda N:t2*N-t1*np.sqrt(N)-t0; N1=K1*K1+1;","N1=K1*K1+1; s_=np.sqrt(N1); tail=lambda N:(t2-t1/(2*s_))*N-t1*s_/2-t0;")
exec(compile(src,'certify_repaired','exec'),mc.__dict__)
code=open(R+'prog/mid_cert.py').read().split("if __name__=='__main__':")[1]
code=code.replace("print('kap ","print('MODE "+MODE+" kap ")
import textwrap; exec(compile(textwrap.dedent(code),'main','exec'),mc.__dict__)
