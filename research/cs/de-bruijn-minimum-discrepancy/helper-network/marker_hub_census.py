from random import Random
from collections import Counter
from time import monotonic
from attach_exceptions import rep,phases,key,free,word_source
def gaps(d):
 out=set()
 for w in phases(rep(d)):
  if w[0]in w[1:]:continue
  for q in range(5):
   v=tuple((a+q)%5 for a in w)
   if word_source(v)is not None:out.add((sum(v)-len(w))%5)
 return out
def run(N,n):
 R=Random(724+N);C=Counter();T=monotonic();bad=[]
 for _ in range(n):
  w=(3,)+tuple(R.randrange(3)for _ in range(N-1))
  if min(w.count(a)for a in range(3))<2:continue
  G=gaps(key(w));g=(sum(w)-N)%5
  if not G:C['unreserved']+=1
  elif G=={g}:C['compatible']+=1
  else:
   C['conflict']+=1
   if len(bad)<4:bad.append((w,g,G))
 print(N,C,'sec',round(monotonic()-T,3),'examples',bad,flush=True)
if __name__=='__main__':
 for n in (12,20,30,50):run(n,10000)
