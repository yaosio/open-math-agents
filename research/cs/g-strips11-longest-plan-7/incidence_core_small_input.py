from incidence_early_trigger_bound import *
from complement_incidence_topologies import bins,total
from incidence_goal_envelope import envelope
from math import prod
import sys
n=int(sys.argv[1]);R=[]
for E,a in connected_topologies(n).items():
 if n-len(set(x for e in E for x in e))+1!=3 or bridges(E):continue
 B=bins(E);R.append((prod(total(tuple(b))for b in B),E,B))
R.sort()
with open(f'incidence-core-small-n{n}.txt','w')as f,open(f'incidence-core-small-n{n}.txt.goal-envelope','w')as q:
 print(n,len(R),file=f);print(len(R),file=q)
 for ix,(raw,E,B) in enumerate(R):
  P=1+max(bound(norm(E[:i]+E[i+1:]))for i in range(n));L=51-2*(7-n)-(7-n)*P
  assert L>P-1
  cuts=[]
  for S in range(1,1<<n):
   d=bound(norm(tuple(e for i,e in enumerate(E)if not(S>>i&1))))
   c=(L-1-d)//(d+1)
   if c>=S.bit_count():cuts.append((S,c))
  # Remove inequalities dominated by a stricter subset with >= threshold.
  cuts=[(S,c)for S,c in cuts if not any(Q!=S and Q&S==Q and h>=c for Q,h in cuts)]
  print(raw,L,len(B),len(cuts),file=f)
  for S,c in cuts:print(S,c,file=f)
  for b in B:print(len(b),*b,file=f)
  Z=envelope(B);print(len(Z),file=q)
  for u in Z:print(*u,file=q)
  print(ix,'target',L,'maxbin',max(map(len,B)),'raw',raw,'projection masks',len(cuts),flush=True)
