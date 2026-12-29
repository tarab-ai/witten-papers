from toric import *
n=[2,3,1,3,2,2,1,12]
v=rays(n); print(v)
for A1 in [(1,2),(2,2)]:
  for A5 in [(1,2),(2,2)]:
    lof=[0,A1[0],2,0,2,A5[0],0,0,4,0]; log=[0,A1[1],3,0,3,A5[1],0,0,5,0]
    M=Model(n,lof,log)
    ok,r=report(M,['su2','g2',None,'g2','su2',None,None,'e8']); print('D1',A1,'D5',A5,'consistent:',ok); print(r)
