from rich_entry import *
from functools import lru_cache
def neighbors(w,bad):
 N=len(w);C=Counter(w);b=w[0]
 for i,x in enumerate(w[1:],1):
  for y in range(5):
   if x==y or y==b:continue
   u=w[:i]+(y,)+w[i+1:]
   if word_source(u) is not None and key(u) not in bad:yield u
def solve(n,pa,pb):
 bad,RK,exc,R=go(n,pa,pb);C=Counter();M=Counter();t=time.monotonic()
 @lru_cache(maxsize=300000)
 def ent(w):return entry(w,bad)
 for j,w in enumerate(R):
  e=ent(w)
  if e is None:
   lack=sum(max(0,2-w.count(a))for a in (0,1,2))
   if lack<=2:
    e=next((2 for v in neighbors(w,bad) if ent(v) in(0,1)),None)
  C[e]+=1;M[w[0],e]+=1
  if j%10000==0:print('progress',n,j,C,'secs',round(time.monotonic()-t,2),flush=True)
 print(n,'two-step census',C,M,'sec',round(time.monotonic()-t,3),flush=True)
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):solve(n,pa,pb)
