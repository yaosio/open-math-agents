"""How many forced orbit types have a normalized ternary representative
whose first letter is one of the least frequent types, so a single
marker erasure can recover it unambiguously? Tests a specific
matching rule, not existence. Only 3^N representatives."""
import itertools,collections,sys,time
def key(w):
 p=[(w[-1]-w[0]-1)%5]+[(a-b)%5 for a,b in zip(w,w[1:])]
 return min(tuple(p[i:]+p[:i])for i in range(len(w)))
def go(n):
 start=time.monotonic()
 seen=set();rich=set();covered=set();richcover=set();allcover=set();candidates={};alias=0
 for w in itertools.product(range(3),repeat=n):
  k=key(w);seen.add(k)
  counts=[w.count(a)for a in range(3)]
  if min(counts)>=3:rich.add(k)
  if min(counts)>=2 and counts[w[0]]==min(counts):
   # unique least frequent after head replaced
   covered.add(k)
   if min(counts)>=3:richcover.add(k)
   mk=key((3,)+w[1:])
   if mk in candidates and candidates[mk]!=k:alias+=1
   candidates[mk]=k
  if min(counts)>=3:allcover.add(k)
 print(n,'forced',len(seen),'covered',len(covered),'rich',len(rich),'rich covered',len(richcover),'aliases',alias,'sec',round(time.monotonic()-start,2),flush=True)
for n in map(int,sys.argv[1:]):go(n)
