import pickle,numpy as np
out,roots,T,gens,pos=pickle.load(open('all16.pkl','rb')); n=248
red=[];v=[1,0,0,0]
for k in range(10): red.append(v); v=[-v[3],v[0]+v[3],v[1]-v[3],v[2]+v[3]]
red=np.array(red)
nz=lambda i,j:T[i,j]
# TT[i][j][k] = coefficient of b_k in [i,[j,k]]
def trv(i,j): # vector over k
    M=T[j]            # M[k,l]: [j,k]_l
    return np.einsum('kl,lk->k',M,T[i])
A={}
for r in range(240): A[r]=trv(r,(r+120)%240)
H=np.array([[trv(240+a,240+b) for b in range(8)] for a in range(8)])
al=np.exp(1j*np.pi/5)
for o in out:
    if o['nm'] not in ('E6A1 11','A4A2A1 12'): continue
    res={}
    for m in (1,3):
        e=(2*m*o['w'])%10
        fixed=[r for r in range(240) if e[r]==0]
        val={}
        for r in fixed:
            c=tuple((60*(A[r][:,None]*red[e]).sum(0)//int(A[r].sum())).tolist()) if (60*(A[r][:,None]*red[e]).sum(0)%int(A[r].sum())==0).all() else 'frac'
            val.setdefault(c,[]).append(r)
        MH=np.einsum('abk,kc->abc',H,red[e])
        res[m]=(val,MH)
        print(o['nm'],'alpha^',m,'fixed roots',len(fixed),{k:(len(v),v[0]) for k,v in val.items()},'sum A',set(int(x.sum()) for x in A.values()))
    for m in (1,3):
        c=[k for k,v in res[m][0].items() if len(v)==2][0]
        # same constant expressed for both roots numerically
        for m2 in (1,3):
            cn=sum(c[i]*al**i for i in range(4)); # res are expressed in al for both m
            M=60*np.einsum('abc,c->ab',res[m2][1],al**np.arange(4))-cn*H.sum(-1)
            print('  const from',m,c,round(cn.real,4),'tested on',m2,'min|root val|',min(abs(sum(k[i]*al**i for i in range(4))-cn) for k in res[m2][0]).round(4),'det',np.linalg.det(M).round(2))
