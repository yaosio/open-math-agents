from quotient_tag_lift import *
import time
t=time.time()
for g in [758,995]:
 for p in sorted(Path('.').glob(f'proj-{g}-neighbors*.txt')):
  counts=collections.Counter()
  for row in p.read_text().splitlines():
   q=list(map(int,row.split()));B=[];seen=set()
   for x in q:B.append(x^g if x in seen else x);seen.add(x)
   s=system(B,g)
   if s is None:raise Exception('bad neighbor')
   eq,C=s;b=eliminate(eq,50)
   if b is None:counts['parity contradiction']+=1;continue
   free=[i for i in range(50) if i not in b];counts[f'free {len(free)}']+=1
   if len(free)>22:counts['unresolved']+=1;continue
   for u in range(1<<len(free)):
    z=sum(1<<i for j,i in enumerate(free) if u>>j&1)
    for j,(row,c) in sorted(b.items()):
     if ((row&z).bit_count()&1)!=c:z|=1<<j
    if all(any((x&z).bit_count()&1 for x in cl) for cl in C):
     B=[x^(g if z>>i&1 else 0) for i,x in enumerate(q)]
     assert len(set(B))==50 and len({x^y for x,y in itertools.combinations(B,2)})==1023
     print('FOUND',B);Path('solution.json').write_text(json.dumps(B));raise SystemExit
  print(p,counts,'seconds',time.time()-t)
