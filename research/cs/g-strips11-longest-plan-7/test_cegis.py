import random
from cut_cegis import Cube
from rank_sat import bfs
rng=random.Random(77)
count=0;short=0;unreachable=0
for n in range(2,8):
 C=Cube(n);A=C.A
 for _ in range(160):
    act={i for i in range(len(A))if rng.random()<rng.uniform(.02,.5)}
    g=rng.randrange(1,1<<n);m=C.masks(act);d,_,_=bfs(n,{A[i]for i in act})
    ls,R=C.layers(m,stop=g)
    assert bool(R>>g&1)==(g in d)
    if g in d:
      assert len(ls)-1==d[g]
      su=C.short_support(act,ls,g,rng)
      su=C.minimize_short(su,g,d[g]+1,rng)
      dd,_,_=bfs(n,{A[i]for i in su});assert dd[g]<=d[g]
      short+=1
    else:
      assert R==sum(1<<s for s in d)
      B=C.layers(m,g,True)[1]
      # Direct reverse reachability from each state.
      # Cross-cut clauses must be violated by current unreachable candidate.
      assert not(R&B)
      for U,rev in [(R,False),(B,True)]:
          cut=set(C.cut(U,rev));assert not(cut&{i+1 for i in act})
          # Complete universe reaches every state; direct cut exists.
          assert cut
      unreachable+=1
    count+=1
print('CEGIS controls',count,'short-support',short,'unreachable cuts',unreachable)
