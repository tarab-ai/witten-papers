from build import *
def chain(s):
    n=[];a=[]
    for x in s.split():
        c,_,g=x.partition(':'); n.append(int(c)); a.append(g or None)
    return n,a
CASES=[('NEW, SU(2) row     ','2:su2 3:g2 1 3:g2 2:su2 2 1 12:e8'),
       ('NEW, SU(2)xU(1) row','2:su2 3:so7 1 3:g2 2:su2 2 1 12:e8'),
       ('published #37 (+control)','3:g2 1 3:g2 2:su2 2 1 11:e8'),
       ('published #38 (+control)','3:so7 2:su2 1 5:f4 1 3:g2 2:su2 2 1 12:e8'),
       ('published #74 corrected (+control)','3:so7 1 3:g2 2:su2 2 1 11:e8'),
       ('published #12 (+control)','3:g2 1 4:so8 1 3:g2 2:su2 2 1 12:e8'),
       ('published #69 (+control)','3:so7 1 4:so8 1 3:g2 2:su2 2 1 12:e8'),
       ('so8 instead of so7 (-control, rules forbid)','2:su2 3:so8 1 3:g2 2:su2 2 1 12:e8'),
       ('su3 on the end (-control, rules forbid)','2:su3 3:g2 1 3:g2 2:su2 2 1 12:e8'),
       ('empty 2 before su2 so7 (-control, rules forbid)','2 2:su2 3:so7 1 3:g2 2:su2 2 1 12:e8'),
       ('f4 next to the e8 neighbour (-control)','2:su2 3:g2 1 3:f4 2:su2 2 1 12:e8'),
       ('last number 11 (NOT a control: the local model does not see the last number; contraction fixes it)','2:su2 3:g2 1 3:g2 2:su2 2 1 11:e8'),
       ('so7 on both -3 (-control, rules forbid so7+so7)','2:su2 3:so7 1 3:so7 2:su2 2 1 12:e8')]
import sys
if __name__=='__main__':
 for name,s in CASES:
    n,a=chain(s)
    try: r=realise(n,a)
    except Exception as e: r=(False,'error',repr(e)[:200])
    print(f"{'REALISED' if r[0] else 'not realised'}  {name}:  {s}")
    if r[0]: print('   orders chosen',r[1]); print(r[2])
    else: print('   ',str(r[2])[:900])
    sys.stdout.flush()
