"""Exact monotone anchor-family decision diagram.
A node (v, exclude, include) is OR(exclude, Y[v] AND include).
The true root means the chosen code contains at least one enumerated anchor.
"""
from collections import Counter
from functools import lru_cache
import json,sys,time
def diagram(anchors,order):
 rank={x:i for i,x in enumerate(order)}
 nodes=[None,None];unique={}
 rootfamily=tuple(sorted(tuple(sorted(a,key=rank.get)) for a in anchors))
 @lru_cache(None)
 def go(F):
  if not F:return 0
  if F[0]==():return 1 # empty anchor accepted
  v=min((a[0] for a in F),key=rank.get)
  z=tuple(a for a in F if a[0]!=v)
  o=tuple(a[1:] for a in F if a[0]==v)
  lo,hi=go(z),go(o)
  key=(v,lo,hi)
  if key not in unique:unique[key]=len(nodes);nodes.append(key)
  return unique[key]
 r=go(rootfamily)
 # Every path ending in terminal 1 represents one anchor, exactly.
 def expand(i):
  if i==0:return set()
  if i==1:return {()}
  v,a,b=nodes[i]
  return expand(a)|{(v,)+q for q in expand(b)}
 assert expand(r)==set(rootfamily)
 return nodes,r
def choose(anchors):
 f=Counter(x for a in anchors for x in a);outs=[]
 for name,order in [('numeric',sorted(f)),('frequent',sorted(f,key=lambda x:(-f[x],x))),('rare',sorted(f,key=lambda x:(f[x],x)))]:
  t=time.monotonic();N,r=diagram(anchors,order);outs.append((len(N),N,r,name));print(name,'nodes',len(N)-2,'sec',round(time.monotonic()-t,3),flush=True)
 return min(outs,key=lambda x:x[0])[1:]
def load(branch):
 raw=json.load(open('/tmp/a373-required-labeled-anchors8.json' if branch=='high' else '/tmp/a373-required-labeled-anchors.json'));R=set()
 for a in raw:
  anchor=next(w for w in a if w//3==324)
  flip=anchor%3==2;q=[]
  for w in a:
   c=w%3
   if flip and c:c=3-c
   q.append(3*(w//3)+c)
  # fixed triangle is already forced by proper coloring (0, 973, 812).
  assert {0,973,812}<=set(q);R.add(tuple(sorted(set(q)-{0,973,812})))
 return R
if __name__=='__main__':
 for branch in ('high','low'):
  A=load(branch);print(branch,len(A),'after removing fixed triangle',flush=True);N,r,name=choose(A);print('best',name,len(N)-2,'node clauses',4*(len(N)-2),'original',len(A)*(9 if branch=='high' else 8)+1,flush=True)
  json.dump(dict(nodes=N,root=r,order=name),open(f'/tmp/a373-{branch}-anchor-zdd.json','w'))
