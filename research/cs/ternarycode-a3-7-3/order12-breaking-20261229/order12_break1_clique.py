"""Exact one-broken-orbit constructive search in the known order12 group.
All full eligible orbits are weighted clique labels. One compatible partial
orbit of size 1 mod3 changes the total to100. Cache repeated allowed masks.
"""
from itertools import product,permutations,combinations
from collections import defaultdict,Counter
from pathlib import Path
import time,sys,json
P=list(permutations(range(3)));pi=list(map(int,'3421056'));s=list(map(int,'5542230'));W=list(product(range(3),repeat=7));I={w:i for i,w in enumerate(W)}
def g(x):
 y=[0]*7
 for i in range(7):y[pi[i]]=P[s[i]][x[i]]
 return tuple(y)
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
O=[];seen=set()
for w in W:
 if w in seen:continue
 o=[];v=w
 while v not in o:o.append(v);v=g(v)
 assert v==w;seen.update(o);O.append(o)
Q=[o for o in O if all(hd(a,b)>=3 for a,b in combinations(o,2))];weights=list(map(len,Q));assert all(w%3==0 for w in weights)
A=[sum(1<<j for j,p in enumerate(Q) if all(hd(a,b)>=3 for a in o for b in p)) for o in Q];allmask=(1<<len(Q))-1
# For any word, exact list of full orbit labels compatible with it.
allow={w:sum(1<<j for j,o in enumerate(Q) if all(hd(w,v)>=3 for v in o)) for w in W}
raw=0;unique={};t=time.monotonic()
for i,o in enumerate(O):
 for k in range(1,len(o),3):
  for p in combinations(o,k):
   if any(hd(a,b)<3 for a,b in combinations(p,2)):continue
   raw+=1;m=allmask
   for a in p:m&=allow[a]
   unique.setdefault((k,m),tuple(p))
print('partial subsets',raw,'unique allowed masks by size',len(unique),'secs',time.monotonic()-t,flush=True)
def colors(mask):
 order=[];bounds=[];q=mask;cap=0
 while q:
  z=q;cl=[]
  while z:
   b=z&-z;i=b.bit_length()-1;cl.append(i);z-=b;q-=b;z&=~A[i]
  cap+=max(weights[i] for i in cl)
  for i in cl:order.append(i);bounds.append(cap)
 return order,bounds,cap
# Sort by slack so tight queries first; a common mask for larger partial
# dominates smaller partial (can trim arbitrary words of a >=100 witness).
cand=[];pruned=0;seen=set()
for (k,m),p in sorted(unique.items(),reverse=True):
 if m in seen:continue
 seen.add(m);c=colors(m)[2]
 if k+c<100:pruned+=1;continue
 cand.append((k+c-100,k,m,p))
print('weighted color rejects',pruned,'survivors',len(cand),'by size',dict(Counter(k for _,k,_,_ in cand)),flush=True)
# Any >=100 actual code yields a valid100 subset; no reconstruction of missing orbit required.
# Exact search on full-orbit graph; memo infeasible mask with smallest tested residual target.
no={};nodes=0;cap=False;found=None;deadline=time.monotonic()+float(sys.argv[1] if len(sys.argv)>1 else 90)
def search(mask,target,path):
 global nodes,cap
 nodes+=1
 if nodes%4096==0 and time.monotonic()>deadline:cap=True;return None
 if target<=0:return path
 if not mask or no.get(mask,10**9)<=target:return None
 order,bounds,ub=colors(mask)
 if ub<target:no[mask]=min(no.get(mask,10**9),target);return None
 orig=mask
 for j,b in reversed(list(zip(order,bounds))):
  if b<target:break
  ans=search(mask&A[j],target-weights[j],path+[j])
  if ans is not None:return ans
  if cap:return None
  mask&=~(1<<j)
 no[orig]=min(no.get(orig,10**9),target);return None
for n,(_,k,m,p) in enumerate(sorted(cand)):
 if time.monotonic()>deadline:cap=True;break
 ans=search(m,100-k,[])
 if ans is not None:
  q=list(p)+[w for j in ans for w in Q[j]];assert len(set(q))==len(q) and len(q)>=100 and all(hd(a,b)>=3 for a,b in combinations(q,2));q=q[:100];Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in q)+'\n');found=q;print('VERIFIED ANSWER',len(q), 'query',n,'nodes',nodes,flush=True);break
 if cap:break
 if n%100==0:print('query',n,'nodes',nodes,'memo',len(no),flush=True)
print('END checked',n+1 if cand else 0,'of',len(cand),'nodes',nodes,'memo',len(no),'capped',cap,'answer',bool(found),'secs',time.monotonic()-t,flush=True)
