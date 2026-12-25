"""Small-bin prefixes + maximal unknown bin cap. Independent exact count
of which prefixes remain possible before constructing any huge bin.
"""
from incidence_goal_envelope import envelope,read,M
from itertools import product
from collections import Counter

def options(b):
 # direct row choices for <=3 vertices, weak connected conditional graph
 O=[]
 for e in b:
  vals=[tuple(x for x in q if x is not None) for q in product(*[[None]+[p for p in b if p//2==k]for k in range(7)if k!=e//2])]
  O.append(vals+[(e^1,)])
 for q in product(*O):
  R={p:set()for p in b};W={p:set()for p in b}
  for e,ps in zip(b,q):
   for p in ps:
    if p==e^1:continue
    R[p].add(e);W[p].add(e);W[e].add(p)
  S={b[0]}
  while True:
   Q=S|set.union(*(W[p]for p in S))
   if Q==S:break
   S=Q
  if len(S)!=len(b):continue
  for p in b:
   for r in b:
    if p in R[r]:R[r]|=R[p]
  C={e:[0 if not ps or not (t:=sum((g>>(f//2)&1)==f%2 for f in R[e]|{e})) else 51 if e in R[e] else t for g in range(128)]for e,ps in zip(b,q)}
  U=any(ps==(e^1,)for e,ps in zip(b,q))
  yield q,R,C,U

def run(B):
 j=max(range(len(B)),key=lambda j:len(B[j]));D=[list(options(b))if i!=j else [None]for i,b in enumerate(B)];Renv=envelope(B)
 total=surv=gg=0;hist=Counter();kept=[]
 for Q in product(*D):
  total+=1;U=sum(1<<i for i,x in enumerate(Q)if x is not None and x[3])
  # unknown bin may have unconditionals; this weakens admissibility.
  U|=1<<j
  G=[]
  for g in range(128):
   if Renv[U][g]<51:continue
   T={2*i+(g>>i&1)for i in range(7)};cap=[51 if any(e in T for e in B[j]) else 0]*14
   lo=[0]*14
   for i,x in enumerate(Q):
    if i==j:continue
    for e,ps in zip(B[i],x[0]):cap[e]=x[2][e][g];lo[e]=len(ps)
   if any((not cap[e] or cap[e]<lo[e])for e in T)or any(cap[e]<lo[e]for e in range(14)):continue
   if any(cap[e]<lo[e^1]-int((e^1)in T)for e in range(14)):continue
   q=sorted(2*min(cap[f],cap[f^1])+int(cap[f]>cap[f^1])for f in T)
   if any((sum(q[:k])+1)*M[7-k]+sum(q[:k])<51 for k in range(1,8)):continue
   G.append(g)
  if G:surv+=1;gg+=len(G);hist[len(G)]+=1;kept.append((Q,G))
 return total,surv,gg,hist,kept
if __name__=='__main__':
 for t,c,B in read('complement-rank3-bridgeless-n7.txt'):
  if t<30:continue
  a,b,g,h,_=run(B);print(t,'prefix',a,'survives',b,'goals',g,'hist',dict(h),flush=True)
