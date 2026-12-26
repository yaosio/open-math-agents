"""Exact measurement: one normalized edit into structurally proved rich b3
or coherent b4-to-marker3 hub. A candidate endpoint must be a normalized
private helper; b4 endpoint also meets the enlarged hub witness test.
This measures root family coverage, not arbitrary-order completeness."""
from roots_global import *
from collections import Counter
def hub3(w):
 return w[0]==3 and all(w.count(a)>=2 for a in (0,1,2))
def hub4(w):
 return w[0]==4 and all(w.count(a)>=2 for a in (0,1,2)) and 3 in w and all(w.index(a)<len(w)-1-w[::-1].index(a+1) for a in range(3))
def one_extra(w):return w[0]==4 and w.count(3)==1 and all(w.count(a)>=2 for a in (0,1,2))
def ordered_hub4(w):return w[0]==4 and all(w.count(a)>=2 for a in (0,1,2)) and 3 in w and len(w)-1-w[::-1].index(0)<w.index(3)
def weak_hub4(w):
 if len(w)<9 or w[0]!=4 or w.count(0)<2 or min(w.count(a)for a in (1,2))<1 or 3 not in w or len(w)-1-w[::-1].index(0)>=w.index(3):return False
 return all(w.count(a)>=2 or (w.index(a-1)<w.index(a) and w.index(a-1)<len(w)-1-w[::-1].index(a+1)) for a in (1,2))
def rich(w):return hub3(w)or hub4(w)or ordered_hub4(w)or weak_hub4(w)
def entry(w,bad):
 if rich(w):return 0
 b=w[0];C=Counter(w)
 # Necessary count deficits can be repaired with a single edit only
 # if their total is at most one, and it must edit a deficient target.
 lack=[a for a in (0,1,2)for _ in range(max(0,2-C[a]))]
 if len(lack)>1:return None
 targets=lack or list(range(5))
 N=len(w);A=word_source(w)
 if A is None:return None
 for i,x in enumerate(w[1:],1):
  for y in targets:
   if x==y or y==b or (x in (0,1,2)and C[x]<=2):continue
   u=w[:i]+(y,)+w[i+1:]
   if not rich(u):continue
   V=word_source(u)
   if V is not None and key(u) not in bad:return 1
 return None
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):
  bad,RK,exc,R=go(n,pa,pb);C=Counter();D=Counter();t=time.monotonic()
  for w in R:
   e=entry(w,bad);C[e]+=1;D[w[0],e]+=1
  print(n,'one-step census',C,D,'secs',round(time.monotonic()-t,3),flush=True)
