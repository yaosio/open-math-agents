# Exact restricted search: all cyclic de Bruijn words with discrepancy <= n
# on coprime alphabets 2 and 3; discard as soon as a pair's prefix range exceeds n.
from collections import Counter
from test_product import disc,db
def cycles(k,n):
    N=k**n;a=[0]*n;c=[n]+[0]*(k-1);lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
    for i in range(k):
      for j in range(i):lo[i][j]=min(0,c[i]-c[j]);hi[i][j]=max(0,c[i]-c[j])
    used={tuple(a)}; stats=Counter()
    def go():
      stats['visited']+=1
      if len(a)==N:
        if db(a,k,n):yield tuple(a)
        return
      for x in range(k):
        win=tuple(a[-n+1:]+[x])
        if win in used:continue
        c[x]+=1
        changed=[];safe=True
        for y in range(k):
          if x==y:continue
          i,j=max(x,y),min(x,y);d=c[i]-c[j]
          l,h=lo[i][j],hi[i][j];changed.append((i,j,l,h));lo[i][j],hi[i][j]=min(l,d),max(h,d)
          if hi[i][j]-lo[i][j]>n:safe=False
        if safe:
          used.add(win);a.append(x);yield from go();a.pop();used.remove(win)
        else:stats['discrepancy_pruned']+=1
        for i,j,l,h in changed:lo[i][j],hi[i][j]=l,h
        c[x]-=1
    yield from go()
    print(k,n,stats)
U=list(cycles(2,3));V=list(cycles(3,3));print('optimal cyclic counts',len(U),len(V))
out=Counter()
for a in U:
 for b in V:
  w=[3*a[t%len(a)]+b[t%len(b)] for t in range(len(a)*len(b))]
  assert db(w,6,3)
  out[disc(w,6)]+=1
print('order3 product discrepancy histogram',dict(sorted(out.items())))
