import itertools,collections
# row lower bounds (capped rows use zero), established at k2 budget2.
rows={(0,0):1,(0,1):0,(0,2):0,(1,0):3,(1,1):0,(1,2):0}
odd=[i for i in range(64)if i.bit_count() in (3,5)]
X={1<<i for i in range(6)}
best={}
for u,v in itertools.combinations(odd,2):
 B=X|{u,v};C=collections.Counter(b^t for b in B for t in X)
 for g in range(1,64,1):
  if g.bit_count()%2==0:continue
  eb=sum(max(0,C[b^g]-1)for b in B);eb+=eb%2
  cost=0;ok=True
  for j in range(6):
   r=((u>>j)&1)+((v>>j)&1);bit=(g>>j)&1
   if not r:ok=False;break
   cost+=0 if r==2 else (13 if bit else 5)
  if not ok:continue
  add=0
  for a,b in itertools.combinations(range(6),2):
   m=(1<<a)|(1<<b)
   r=((u&m).bit_count()%2)+((v&m).bit_count()%2)
   bit=(g&m).bit_count()%2
   add+=rows[bit,r]
  score=98+2*eb+cost+add
  k=tuple(sorted((u.bit_count(),v.bit_count())))
  if k not in best or score<best[k][0]:best[k]=(score,u,v,g,eb,cost,add)
print(best)
