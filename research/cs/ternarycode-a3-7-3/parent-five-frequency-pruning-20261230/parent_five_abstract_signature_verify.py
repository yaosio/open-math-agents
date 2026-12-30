"""Independent exact explanation of abstract two-coordinate obstructions.
Each hidden trit is a proper 3-coloring of E1. Let its signature be subset
of E2 whose endpoints share a color. Two trits lift iff their signatures
are disjoint. Enumerate unlabeled E1 colorings, retain inclusion-minimal
equality signatures, prove pairwise intersection. No SAT reliance.
"""
import json,sys,itertools as I,time
P=json.load(open(sys.argv[1]));result=[]
for i,p in enumerate(P):
 n=p['n'];A=[set() for _ in range(n)];E=[]
 for k,a,b in p['edges']:
  if k==1:A[a].add(b);A[b].add(a)
  elif k==2:E.append((a,b))
  else:raise ValueError(k)
 col=[-1]*n;S=set();nodes=0;leaves=0
 def dfs(used):
  global nodes,leaves
  nodes+=1
  todo=[v for v in range(n) if col[v]<0]
  if not todo:
   leaves+=1;z=sum(1<<j for j,(a,b) in enumerate(E) if col[a]==col[b]);S.add(z);return
  v=max(todo,key=lambda v:(len({col[w] for w in A[v] if col[w]>=0}),len(A[v]),-v));bad={col[w] for w in A[v] if col[w]>=0}
  for a in range(min(used+1,3)):
   if a in bad:continue
   col[v]=a;dfs(max(used,a+1));col[v]=-1
 t=time.monotonic();dfs(0)
 M=[]
 for z in sorted(S,key=lambda z:(z.bit_count(),z)):
  if not any(z&q==q for q in M):M.append(z)
 assert M and 0 not in M
 assert all(a&b for a in M for b in M)
 common=(1<<len(E))-1
 for z in M:common&=z
 minint=min((a&b).bit_count() for a in M for b in M)
 # Find smallest hitting set (if small): all equality signatures hit by set.
 hit=None
 for k in range(1,5):
  for q in I.combinations(range(len(E)),k):
   m=sum(1<<j for j in q)
   if all(z&m for z in M):hit=q;break
  if hit is not None:break
 print(i,'vertices',n,'E2',len(E),'colorings',leaves,'signatures',len(S),'minimal',len(M),'minsize',min(z.bit_count() for z in M),'common',common.bit_count(),'minintersection',minint,'hitting',hit,'nodes',nodes,'sec',round(time.monotonic()-t,4),flush=True)
 result.append(dict(n=n,E2=E,colorings=leaves,signatures=len(S),minimal=M,common=common,minintersection=minint,hitting=hit))
json.dump(result,open(sys.argv[2],'w'))
