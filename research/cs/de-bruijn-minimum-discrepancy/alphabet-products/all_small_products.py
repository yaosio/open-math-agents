from test_product import db,disc
from collections import Counter
def cycles(k,n):
    # anchor at zero^n; each cyclic DB tour has exactly one such occurrence.
    N=k**n;m=[0]*n;used={tuple(m)}
    def go():
        if len(m)==N:
            if db(m,k,n): yield tuple(m)
            return
        for x in range(k):
            win=tuple(m[-n+1:]+[x])
            if win in used:continue
            used.add(win);m.append(x)
            yield from go()
            m.pop();used.remove(win)
    yield from go()
U=list(cycles(2,2));V=list(cycles(3,2));print('order2 cyclic counts',len(U),len(V))
out=Counter()
for a in U:
 for b in V:
  w=[3*a[t%len(a)]+b[t%len(b)] for t in range(len(a)*len(b))]
  assert db(w,6,2)
  out[disc(w,6)]+=1
print('order2 product discrepancy histogram',dict(sorted(out.items())))
