# Context (true and complete): pure mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). It has nothing to do with cryptography, code-breaking or security.
"""outer_cert.py (unchanged copy) with certify() repaired as in recert.py (symmetrised second-order coefficients, correct lower bound for the high modes). Same arguments as outer_cert.py.
With the single argument 'frame': frame_cert.py for the OLD frame (mid_final.npz) on the last element, which outer_cert.py uses at T2 but frame_cert.py does not cover."""
import os,sys
R=str(__import__('pathlib').Path(__file__).resolve().parents[2] / 'existence') + '/'; sys.path.insert(0,R)
import inspect
import mid_cert as mc
if sys.argv[1]=='frame':
    import frame_cert as fc
    D=mc.load('mid_final.npz'); mc.Mat.strict=False; X=mc.Ctx(104,3); k=71; (y,yt),(n,_)=D.tm(D.F[3*k:3*k+4],k,.5,.5,X),D.tm(D.N[3*k:3*k+4],k,.5,.5,X); Y,q=fc.seven(y,yt,n,X,D.KS).inv(); print('old frame, element 71, t in [%.4f,%.4f]: q = %.1e (< 1: transversal)'%(D.ed[k],D.ed[k+1],q)); sys.exit()
src=inspect.getsource(mc.certify)
def rep(s,a,b): assert s.count(a)==1; return s.replace(a,b)
src=rep(src,"    K1,K2=L.K,R.K\n","    K1,K2=L.K,R.K\n    P=[[(P[a_][c_]+P[c_][a_].T).scale(.5) for c_ in (0,1)] for a_ in (0,1)]\n")
src=rep(src,"tail=lambda N:t2*N-t1*np.sqrt(N)-t0; N1=K1*K1+1;","N1=K1*K1+1; s_=np.sqrt(N1); tail=lambda N:(t2-t1/(2*s_))*N-t1*s_/2-t0;")
exec(compile(src,'certify_repaired','exec'),mc.__dict__)
import textwrap; g={'__name__':'x'}; code=open(R+'prog/outer_cert.py').read(); a,b=code.split("if __name__=='__main__':"); exec(compile(a,'outer','exec'),g); g['certify']=mc.certify; exec(compile(textwrap.dedent(b),'main','exec'),g)
