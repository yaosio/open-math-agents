"""Count residue classes of generic ternary representatives. No 5^n enumeration.
Generic means all three letters occur at least three times."""
import itertools,collections,time,sys
from db_A_pair_gadget import encode,decode
def run(n):
 st=time.perf_counter();m=5**(n-1);F=lambda s:s%m*5+(s//m+1)%5
 oid={};reps=collections.defaultdict(set)
 for w in itertools.product(range(3),repeat=n):
  if min(w.count(a)for a in range(3))<3:continue
  s=encode(w)
  if s not in oid:
   i=len(reps);q=[s];a=F(s);oid[s]=i
   while a!=s:oid[a]=i;a=F(a)
  i=oid[s];reps[i].add(sum(w))
 hist=collections.Counter(tuple(sorted(sums))for sums in reps.values())
 for mod in (3,5):
  h=collections.Counter(tuple(sorted({s%mod for s in sums}))for sums in reps.values())
  print(n,'mod',mod,'orbit count',len(reps),'all residues',sum(v for q,v in h.items()if len(q)==mod),'coverage',[sum(v for q,v in h.items()if r in q)for r in range(mod)],'types',len(h),flush=True)
 print('integer sum sets',len(hist),'singleton',sum(v for q,v in hist.items()if len(q)==1),'sec',round(time.perf_counter()-st,3),flush=True)
 for q,v in hist.most_common(10):print(q,v)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):run(n)
