from attach_exceptions import phases,word_source,free
from random import Random
from collections import Counter
def good(u):
 if len(u)<9 or u[0]!=3 or 4 in u or u.count(0)<2 or min(u.count(a)for a in(1,2))<1:return False
 T=u[1:]
 if 3 in T and len(T)-1-T[::-1].index(0)>=T.index(3):return False
 for a in (1,2):
  if T.count(a)==1:
   if a+1 not in T or T.index(a-1)>=T.index(a)or T.index(a-1)>=len(T)-1-T[::-1].index(a+1):return False
 return True
def test():
 R=Random(437);C=Counter()
 for n in (9,12,20,30):
  for _ in range(20000):
   T=tuple(R.randrange(4)for _ in range(n-1));u=(3,)+T
   if not good(u):continue
   C['tested']+=1
   for r,v in enumerate(phases(u)):
    q=(3-v[0])%5;h=tuple((a+q)%5 for a in v)
    if good(h):assert h==u,(u,h)
    if r and v[0] not in v[1:]:assert free(v[1:]),(u,r,v)
    if v[0] not in v[1:]:
     for q in range(5):
      h=tuple((a+q)%5 for a in v)
      if word_source(h)is not None:assert (sum(h)-n)%5==(sum(u)-n)%5,(u,h)
  print(n,C,flush=True)
if __name__=='__main__':test()
