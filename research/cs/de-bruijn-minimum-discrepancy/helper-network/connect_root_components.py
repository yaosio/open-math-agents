"""Deterministic small-neighborhood refinement of quartic root graph.
Connect components by local valid rare-helper edits, then the already
proved global sorting route. Every accepted path is explicitly checked.
Not a proof that all components merge at all orders."""
from roots_global import *
from sort_global import path
from collections import Counter
def solve(N,pa,pb,limit=24):
 bad,RK,exc,R=go(N,pa,pb);st=time.monotonic();P=[5**i for i in range(N)]
 def code(h):return sum(a*p for a,p in zip(h,P))
 data={code(h):h for h in R};keys={u:key(h)for u,h in data.items()};ix0={k:i for i,k in enumerate(RK)}
 parent=list(range(len(ix0)));size=[1]*len(ix0);ix={u:ix0[k]for u,k in keys.items()}
 def root(i):
  while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
  return i
 def union(a,b):
  a,b=root(a),root(b)
  if a==b:return False
  if size[a]<size[b]:a,b=b,a
  parent[b]=a;size[a]+=size[b];return True
 for u,h in data.items():
  a=ix[u]
  for x,p in zip(h,P):
   for y in range(x+1,5):
    v=u+(y-x)*p
    if v in ix:union(a,ix[v])
 counts=Counter(root(i)for i in range(len(parent)));giant=max(counts,key=counts.get)
 members=defaultdict(list)
 for u,i in ix.items():members[root(i)].append(u)
 print('initial components',len(counts),'largest',counts[giant],flush=True)
 # color compatibility guaranteed by complete inconsistent catalogue.
 def valid(h):
  V=word_source(h)
  if V is None:return None
  k=key(h)
  if k in bad:return None
  return V,k
 def sorted_route(h,V,k):
  Q=[];last=None
  for W in path(V,h[0],threshold=None):
   u=(h[0],)+tuple(a%5 for a in W[1:]);q=key(u)
   if q in bad:break
   if last is not None:assert sum(a!=b for a,b in zip(last,u))==1
   Q.append(u);last=u
   if q in ix0 and root(ix0[q])==root(giant):return Q,ix0[q]
  if last is not None:
   q=key(last);assert q in ix0
   return Q,ix0[q]
  return None,None
 paths=[];success=Counter();trials=0
 # Direct root contacts and alternative sorting from one neighbor.
 for comp,us in sorted(members.items(),key=lambda x:len(x[1])):
  if root(comp)==root(giant):continue
  solved=False
  for u in sorted(us)[:min(3,len(us))]:
   h=data[u]
   V,k=valid(h);Q,g=sorted_route(h,V,k)
   if g is not None and root(g)!=root(comp):
    union(comp,g);paths.append(Q);success['sort alone']+=1;solved=True;break
   opts=[]
   for i,x in enumerate(h[1:],1):
    for y in range(5):
     if y in (x,h[0]):continue
     v=h[:i]+(y,)+h[i+1:]
     X=valid(v)
     if X is None:continue
     W,q=X
     if q in ix0 and root(ix0[q])!=root(comp):
      union(comp,ix0[q]);paths.append([h,v]);success['direct']+=1;solved=True;break
     # Favor small support and few remaining inversions.
     inv=sum(a>b for j,a in enumerate(W[1:])for b in W[j+2:])
     opts.append((sum(x!=0 for x in q),inv,v,W,q))
    if solved:break
   if solved:break
   for _,__,v,W,q in sorted(opts)[:limit]:
    trials+=1;Q,g=sorted_route(v,W,q)
    if g is not None and root(g)!=root(comp):
     union(comp,g);paths.append([h]+Q);success['neighbor sort']+=1;solved=True;break
   if solved:break
 counts=Counter(root(i)for i in range(len(parent)))
 print('refined components',len(counts),'largest',max(counts.values()),'success',success,'trials',trials,'sec',round(time.monotonic()-st,3),flush=True)
 print('sizes',Counter(counts.values()).most_common(12),flush=True)
 json.dump(paths,open(f'root-connect-paths-{N}.json','w'))
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):solve(n,pa,pb)
