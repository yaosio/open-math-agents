"""Odd-alphabet structured zero-voltage 4-cycle decomposition, exact group
balance for k=4t+1 with t≠2. Group shifts preserve W balance. Optional
small deterministic shift sweep, not a full D search."""
from itertools import combinations,product
from collections import Counter,defaultdict
import json,sys
def latin(t):
 if t%2:return [[(a+b)*pow(2,-1,t)%t for b in range(t)]for a in range(t)] if t>1 else [[0]]
 assert t>=4
 s=t-1;L=latin(s);R=[r+[None]for r in L]+[[None]*t]
 for a in range(s):
  b=(a+1)%s;v=L[a][b];R[a][b]=s;R[a][s]=v;R[s][b]=v
 R[s][s]=s
 assert all(R[a][a]==a for a in range(t))
 assert all(set(row)==set(range(t))for row in R)
 assert all({R[a][b]for a in range(t)}==set(range(t))for b in range(t))
 return R
def build(k):
 assert k%4==1 and k!=9
 h=pow(2,-1,k);m=(k-1)//2;t=m//2
 cls=lambda x:min(x%k,-x%k)
 group=lambda a:(a-1)//2
 L=latin(t)
 C=[('O',(0,),0,t)]
 for a in range(1,m+1):
  C.extend([(f'I{a}',(a,a,-a,-a),-a,group(a)),
            (f'Z{a}',(0,a,0,-a),-a*h,group(cls(a*h)))])
 in_same=set()
 for a,b in combinations(range(1,m+1),2):
  p,q=sorted((cls((a+b)*h),cls((a-b)*h)))
  assert p!=q and p>0
  gp,gq=group(p),group(q)
  if gp==gq:
   assert gp not in in_same;in_same.add(gp)
   g1,g2=gp,t
  else:g1,g2=L[gp][gq],L[gq][gp]
  C.extend([(f'X{a},{b}',(a,b,-a,-b),-(a+b)*h,g1),
            (f'Y{a},{b}',(a,-b,-a,b),-(a-b)*h,g2)])
 # exact check all arcs present and every lift closes; chunk count.
 edges=Counter();counts=[Counter()for _ in range(t+1)]
 for name,D,w,g in C:
  assert sum(D)%k==0
  for i,d in enumerate(D):
   edges[d%k,D[(i+1)%len(D)]%k]+=1
   counts[g][w%k]+=1
   w+=d
 assert edges==Counter({(a,b):1 for a in range(k)for b in range(k)})
 assert counts==[Counter({a:4 for a in range(k)})for _ in range(t)]+[Counter({a:1 for a in range(k)})]
 return C
def contact(C,k,shift,return_graph=False):
 own=defaultdict(list);parent=list(range(len(C)))
 def root(i):
  while i!=parent[i]:
   parent[i]=parent[parent[i]];i=parent[i]
  return i
 for i,(name,D,w,g) in enumerate(C):
  w+=shift[g]
  for d in D:
   st=w%k,d%k
   if own[st]:
    x,y=root(i),root(own[st][0]);parent[x]=y
   own[st].append(i)
   w+=d
 n=len({root(i)for i in range(len(C))})
 return (n,own)if return_graph else n
def integrate(C,k,shift):
 n,own=contact(C,k,shift,True)
 assert n==1
 adj=defaultdict(list)
 for i,(name,D,w,g)in enumerate(C):
  w+=shift[g]
  for j,d in enumerate(D):
   st=w%k,d%k;w+=d
   adj[st].append((w%k,D[(j+1)%len(D)]%k))
 st0=next(s for s in adj if (s[0],s[1])==(shift[-1]%k,0))
 stack=[st0];out=[]
 while stack:
  s=stack[-1]
  if adj[s]:stack.append(adj[s].pop())
  else:out.append(stack.pop())
 W=[x for x,d in out[::-1][:-1]];D=[(W[(i+1)%len(W)]-W[i])%k for i in range(len(W))]
 assert Counter(W)==Counter({a:k for a in range(k)})
 assert Counter(zip(D,D[1:]+D[:1]))==Counter({(a,b):1 for a in range(k)for b in range(k)})
 return W
if __name__=='__main__':
 for k in map(int,sys.argv[1:]or [5,13]):
  C=build(k);t=(k-1)//4
  print(k,'checked balanced groups',t+1,'cycles',len(C),flush=True)
  best=len(C);best_sh=None
  from itertools import islice
  for sh in islice(product(range(k),repeat=t),10000):
   shift=sh+(0,);n=contact(C,k,shift)
   if n<best:best=n;best_sh=shift
   if n==1:
    W=integrate(C,k,shift)
    json.dump({'k':k,'W':W,'shift':shift},open(f'agent-structured-difference-{k}.json','w'))
    break
  print(k,'minimum components',best,'shift',best_sh,flush=True)
