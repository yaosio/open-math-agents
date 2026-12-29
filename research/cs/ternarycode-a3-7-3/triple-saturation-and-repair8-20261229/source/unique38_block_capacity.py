"""Exact compatible block capacities for unique38 lift, across all 3+3 tail partitions."""
from unique38_lift import *
from collections import defaultdict
def local(A,no):
 # A candidate new words in remaining two slices; exact max and all optimal/max-1 options.
 n=len(A);N=[sum(1<<j for j,b in enumerate(A) if d(a,b)>=3) for a in A]
 best=0;hist=[0]*10;nodes=0
 def dfs(q,k):
  nonlocal best,nodes
  nodes+=1;best=max(best,k);hist[k]+=1
  while q:
   b=q&-q;q-=b;dfs(q&N[b.bit_length()-1],k+1)
 dfs((1<<n)-1,0);return best,hist,nodes
U=[(i,)+w for i in (1,2) for w in V];res=[]
for cc in combinations(range(1,7),3):
 M=defaultdict(list)
 for w in U:M[tuple(w[i] for i in cc)].append(w)
 caps=[];nodes=0
 for tail in product(range(3),repeat=3):
  A=M[tail];b,h,n=local(A,False);caps.append(b);nodes+=n
 res.append((sum(caps),cc,caps,nodes))
for a in sorted(res):print(a)
json.dump(res,open('/tmp/a373-unique38-block-capacity.json','w'))
