import json,itertools as it
from collections import Counter
A=json.load(open('a50-order3-seven-holes.json'))
low=[279,551,823,123,155,235]
for rm in (low[:5],low[1:]):
 B=sorted(set(A)-set(rm));miss=sorted(set(range(1,1024))-{x^y for x,y in it.combinations(B,2)})
 ids={x:i for i,x in enumerate(miss)};full=(1<<len(miss))-1
 def bit(x):return 1<<ids[x] if x in ids else 0
 pool=[]
 for p in range(1024):
  if p in A:continue
  m=sum(bit(p^b) for b in B);pool.append((m.bit_count(),p,m))
 pool.sort(reverse=True)
 maxn=10+sum(s for s,_,_ in pool[:4])
 pool=[(s,p,m) for s,p,m in pool if s+maxn>=len(miss)]
 print('remove',rm,'holes',len(miss),'eligible',len(pool),flush=True)
 nodes=0
 def dfs(start,left,add,covered):
  global nodes
  nodes+=1
  if not left:
   if covered==full:
    print('WITNESS',B+add,flush=True);return True
   return False
  need=full&~covered;n=need.bit_count(); pair=left*len(add)+left*(left-1)//2
  # Bound using actual new hits, not original score.
  vals=[]
  for i,(s,p,m) in enumerate(pool[start:],start):
   if s+len(add)+sum(x[0] for x in pool[start:start+left-1])+pair<n:continue
   for q in add:m|=bit(p^q)
   vals.append((i,(m&need).bit_count(),m))
  if len(vals)<left or sum(sorted((v for _,v,_ in vals),reverse=True)[:left])+left*(left-1)//2<n:return False
  for i,v,m in vals:
   if dfs(i+1,left-1,add+[pool[i][1]],covered|m):return True
  return False
 assert not dfs(0,5,[],0)
 print('NO',nodes,flush=True)
