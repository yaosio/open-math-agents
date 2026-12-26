from near_symbolic_bases import *
from verify_sorted_symbolic import expansions
def main():
 P=json.load(open(prev/'rare_collision_patterns.json'));Q=json.load(open('near-symbolic-bases.json'))
 for n in map(int,sys.argv[1:]):
  t=time.monotonic();H={u for p in P for h,g,f,v in make(p,n,oriented=True)for u in(h,g)};old=set()
  for h in H:
   for i,x in enumerate(h[1:],1):
    for y in range(5):
     if y==x or y==h[0]:continue
     u=h[:i]+(y,)+h[i+1:]
     if word_source(u)is not None:old.add(u)
  new={w for S in Q for w in expansions(S,n)}
  assert old<=new,(n,len(old),len(new),len(old-new),next(iter(old-new)))
  assert all(word_source(w)is not None for w in new)
  print(n,'old all-collision neighbors',len(old),'symbolic expansion',len(new),'misses',len(old-new),'overapprox',len(new-old),'sec',round(time.monotonic()-t,3),flush=True)
if __name__=='__main__':main()
