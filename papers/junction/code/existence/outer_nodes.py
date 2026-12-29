# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
"""FLOATING choice (Z is free): from t = 4.5 to t = 6 the symmetric operator Z of the middle range goes over into (2/sqrt3) Z#, Z# = W^T (Sig + gam m^2) W, the
operator of the outer end, truncated at |k| <= 40.  Writes nodes_40_mid_final.pkl .   usage: python outer_nodes.py [data file of n, psi]"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import outer_cert as oc
from outer_cert import *
import pickle
if __name__=='__main__':
    nm=sys.argv[1] if len(sys.argv)>1 else 'outer_data48.npz'; j0=oc.jets; oc.jets=lambda X:j0(X,nm); Mat.strict=False; KZ=40; D=load('mid_final.npz'); Zn=pickle.load(open(SCR+'nodes_24_mid_final.pkl','rb')); m0=(Zn['g'].shape[-1]-1)//2; m1=int(np.ceil(1.1548*KZ)); q=m1-m0
    pad=lambda a:np.pad(a,[(0,0)]*(a.ndim-2)+[(q,q),(q,q)]); X=Ctx(64,0); cut=slice(X.M-m1,X.M+m1+1); f=2/np.sqrt(3); out={'g':pad(Zn['g'])}
    for c in (1,-1): out[c]={a:pad(b) for a,b in Zn[c].items()}
    herm=lambda a:(a+np.conj(a[...,::-1,::-1]))/2; kc=X.N<=KZ*KZ
    for i,t in enumerate(D.T):
        if t<=4.5+1e-9: continue
        u=min((t-4.5)/1.5,1.); s=u**3*(10-15*u+6*u*u); s=1. if t>=6-1e-9 else s; o=model(X,t,D)
        for c,gam in ((1,-.15),(-1,-1.85)):
            Za=np.array([(m.c[:,:,0]-np.swapaxes(m.c[:,:,0],0,1))/2 for m in o['S']])*f; Zs=(o['Y'].c[:,:,0]+gam*o['mWW'].c[:,:,0])*f; Zs=(Zs+np.swapaxes(Zs,0,1))/2; Za,Zs=herm(Za*kc)[...,cut,cut],herm(Zs*kc)[...,cut,cut]
            a,b=out[c]['Z'][i+1],out[c]['Zs'][i+1]; n=lambda y:np.sqrt((abs(y)**2).sum())
            if i%6==0 or t>=6-1e-9: print('t %.3f s %.3f class %d  |Z_nat - (2/sqrt3)Z#|/|Z| : first order %.4f, zero order %.4f'%(t,s,c,n(a-Za)/n(a),n(b-Zs)/n(b)),flush=True)
            Za=a+s*(Za-a); Zs=b+s*(Zs-b); out[c]['Z'][i+1]=(Za-np.swapaxes(Za,1,2))/2; out[c]['Zs'][i+1]=(Zs+np.swapaxes(Zs,0,1))/2
    pickle.dump(out,open(SCR+'nodes_40_mid_final.pkl','wb'))
