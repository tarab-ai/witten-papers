"""Subject: instantons and 6d theories (mathematical physics); nothing here concerns cryptography.
The dimension formula with nothing fitted. Atiyah-Patodi-Singer on C^2/Gamma (Mekareeya-Ohmori-Tachikawa-Zafrir 1707.04370, 2.12-2.13):
 dim M_inst = 30 * int tr F^2 + (1/2|Gamma|) sum_{g!=1} (chi_248(g)-248)/(2-chi_2(g)),   int tr F^2 = integer - c/120.
 Higgs branch of the 6d theory (their 4.12, stated for Z_k; used here for 2I, where the same coupling to 7d E8 Yang-Mills is assumed): M_inst = (M x O)///G, so dim M = dim M_inst + (dim G + rank G)/2 = + 128 for G = E8.
 The part of the quiver to the right of the first e8 curve adds multiples of 30 (checked below)."""
import sys,pathlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'all-rows'))
from levels import *
su2,g2,f4,e8=3,14,52,248
block=29*11+2*8-(2*(g2+su2)+f4); print('one more e8 curve with its block adds',29-e8+block)
def corrected():
    L=[(tn(t),build(t)) for t in load()]
    ch=lambda l:([list(x) for x in l],[(i,i+1) for i in range(len(l)-1)],len(l)-1)
    tail=[(3,'g2'),(2,'su2'),(2,None),(1,None),(12,'e8')]
    return L+[('SU(2)',ch([(2,'su2'),(3,'g2'),(1,None)]+tail)),('SU(2)×U(1)',ch([(2,'su2'),(3,'so7'),(1,None)]+tail))]
if __name__=='__main__':
    maps=[((hom_value(x)+128)%30,sorted([(t,int(l)) for t,l in x['cent']],key=str)) for x in HM]
    n=0; used=set()
    for sg,t in((-1,'-c/120 (theorem)'),(1,'+c/120 (wrong sign)')):
        print('integer dimensions with',t,':',sum((h(x['m'])+sg*Q(x['c'],4)).denominator==1 for x in HM),'of',len(HM))
    for r,(nd,ed,e) in corrected():
        k,_=blow(nd,ed,e); nd=[list(x) for x in nd]; nd[e][0]=6+k
        v=int(value(nd,ed,e)[0])%30; f=flav(nd,ed,e); h=[j for j,m in enumerate(maps) if m==(v,f)]
        n+=len(h)==1; used|=set(h)
        if r=='E8': print('trivial map: predicted',128%30,' theory',v)
    print('theories matched with no fitted constant or sign:',n,' maps used:',len(used))
