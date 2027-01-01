# Context (true and complete): mathematical physics, test of M-theory: energy of N D0-branes; simulation data against a1, a2 from gravity.
import io,contextlib
src=open(__file__.rsplit('/',1)[0]+'/refit.py').read()
with contextlib.redirect_stdout(io.StringIO()): exec(src)
for nm,d in (('2016, T<=0.9',A[:6]),('2016+2022, T<=0.9',low+A[:6]),('2016+2022, T<=0.7',low+A[:4]),('T<=1',low+A)):
    print('#',nm)
    show('a1,a2=13.725 fixed, a3 free',fit(d,['a3'],{'a1':g,'a2':13.725}))
    show('a1,a2 fixed, a3,a4(T^7) free',fit(d,['a3','a4'],{'a1':g,'a2':13.725}))
    show('a1 fixed, a2,a3,a4(T^7) free',fit(d,['a2','a3','a4'],{'a1':g}))
    show('a2=13.725 fixed, a1,a3 free',fit(d,['a1','a3'],{'a2':13.725}))
    for p in (34/5,7.6,8.2):
        P['a4']=p; show(f'a1,a2 fixed, a3,a4(T^{p}) free',fit(d,['a3','a4'],{'a1':g,'a2':13.725}))
    P['a4']=7.0
d=low+A[:6]
f=fit(d,['a3'],{'a1':g,'a2':13.725})[0]['a3'][0]
for T,y,s in d:
    e=a0*T**2.8+g*T**4.6+13.725*T**5.8+f*T**6.4; print(T,y,s,round(e,4),round((y-e)/s,2), 'no a3:',round(a0*T**2.8+g*T**4.6+13.725*T**5.8,4))
print('# other values of a2, a1 from gravity, a3 free, T<=0.9 (2016+2022)')
for v in (3.67,5.8,8.,10.,12.,13.725,16.,18.,20.):
    show(f'a2={v}',fit(low+A[:6],['a3'],{'a1':g,'a2':v}))
print('# all values of arXiv:2210.04881, also T=0.4, 0.6, 0.8 of its Table 3 (mu=0.5, corrected to mu=0), with 2016, T<=0.9')
c2=.018255; r=.0076-c2*.3**.8; cor=lambda T:c2*T**.8+r*(T/.3)**-1.2
more=[(T,y-cor(T),s) for T,y,s in ((.4,.44,.02),(.6,1.138,.017),(.8,2.09,.02))]; print([(T,round(y,4),s) for T,y,s in more])
for nm,dd in (('both',low+more+A[:6]),('2022 only',low+more)):
    print('#',nm)
    show('a1,a2 free, a3=0',fit(dd,['a1','a2'])); show('a1=gravity, a2 free, a3=0',fit(dd,['a2'],{'a1':g})); show('a1=gravity, a2,a3 free',fit(dd,['a2','a3'],{'a1':g}))
    show('a1,a2=13.725 fixed, a3 free',fit(dd,['a3'],{'a1':g,'a2':13.725})); show('a1=gravity, a2=5.8, a3 free',fit(dd,['a3'],{'a1':g,'a2':5.8}))
print('# twelve values, a1 and a2 from gravity, a3 and a4 (a4 T^7) free')
show('a1,a2=13.725 fixed, a3,a4 free',fit(low+more+A[:6],['a3','a4'],{'a1':g,'a2':13.725}))
