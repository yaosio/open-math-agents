"""Test the one-extra-marker bridge lemma against rare reservation
parents over the complete sorted/near-root catalogue."""
from roots_global import *
from attach_exceptions import phases
def admit(w):
 return w[0]==4 and w.count(3)==1 and all(w.count(a)>=2 for a in(0,1,2))and word_source(w)is not None
def check(w):
 assert admit(w);u=(3,)+w[1:]
 G=[]
 for v in phases(u):
  q=(3-v[0])%5;h=tuple((a+q)%5 for a in v)
  if 4 in h or h.count(3)!=2 or min(h.count(a)for a in(0,1,2))<2:continue
  p=(4,)+h[1:]
  if admit(p):G.append(h)
 assert set(G)=={u},(w,u,G)
 return u
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):
  bad,RK,exc,R=go(n,pa,pb);st=time.monotonic();C=0;new=0
  from rich_entry import rich
  for w in R:
   if not admit(w):continue
   check(w);C+=1;new+=not rich(w)
  print(n,'one-extra-marker normalized bridges',C,'new compared to direct hub',new,'seconds',round(time.monotonic()-st,3),flush=True)
