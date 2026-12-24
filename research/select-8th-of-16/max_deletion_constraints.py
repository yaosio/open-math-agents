"""Exact projection constraints induced by forcing each possible maximum.
Use targeted 15-key median lower propagation; count simultaneous
first-move exclusions across outcome-symmetric 16-key openings.
"""
import json,collections,time,sys,os
from itertools import combinations
from functools import lru_cache
from projection_bound import add,below,induced,reduce,TABLE
from disk_oracle import normalize,degree_key
from forward_lower import same
from fast_projection import known
L=collections.defaultdict(list)
files=(['forward-lower.json'] if '--baseline' in sys.argv else ['forward-lower.json','forward-median15-sea.json'])
if os.environ.get('SELECTION_PREFIX_LOWER_JSON'):files.append(os.environ['SELECTION_PREFIX_LOWER_JSON'])
for file in files:
 for P,k,v,src in json.load(open(file)):L[degree_key(tuple(P),k)].append((tuple(P),k,v))
@lru_cache(maxsize=100000)
def lb(P,k):
 P,k=normalize(P,k);v=known(P,k,True)
 v=-1 if v is None else v
 for Q,j,u in L.get(degree_key(P,k),()):
  if same(P,k,Q,j):v=max(v,u)
 if k==len(P)+1-k:
  for Q,j,u in L.get(degree_key(below(P),k),()):
   if same(P,k,Q,j):v=max(v,u)
 return v

def constraints(P,k,b):
 n=len(P);B=below(P);pairs=set((i,j) for i,j in combinations(range(n),2) if not((P[i]|B[i])>>j&1))
 N=len(pairs);tight=0
 for u in range(n):
  if P[u] or k==n:continue
  S=((1<<n)-1)^(1<<u);Q=induced(P,S);c=int(B[u]==0);v=lb(Q,k)
  if v+c>b:return 'reject',N,0,tight,{'max':u,'child lower':v,'charge':c}
  if v+c!=b:continue
  tight+=1
  for i,j in list(pairs):
   if u in (i,j):
    if not c:pairs.remove((i,j))
   else:
    x=i-(i>u);y=j-(j>u)
    if lb(add(Q,x,y),k)>v-1 or lb(add(Q,y,x),k)>v-1:pairs.remove((i,j))
  if not pairs:return 'reject',N,0,tight,{'max':u,'child lower':v,'charge':c}
 return 'unknown',N,len(pairs),tight,None

if __name__=='__main__':
 t=time.time();C=collections.Counter();best=[]
 for P,depth,path in json.load(open('symmetric-16.json')):
  P,k=reduce(tuple(P),8);result,n,remain,tight,w=constraints(P,k,28-depth)
  C['states']+=1;C['states with tight maximum cuts']+=tight>0;C['rejected']+=result=='reject'
  C['comparisons']+=n;C['excluded']+=n-remain
  if n and (remain<n or result=='reject'):best.append((remain,depth,n,tight,result,path,w))
 print(dict(C),'seconds',time.time()-t,flush=True)
 for row in sorted(best,key=lambda a:(a[0],-a[1]))[:20]:print(row,flush=True)
