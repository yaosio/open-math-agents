from incidence_core_bound_recount import *
from incidence_bridge_minimal_counts import raw,conn
from incidence_goal_envelope import envelope
from math import prod
D=load_core_bounds();RANK3_CORE.update(D);bound.cache_clear()
R=[]
for E,a in connected_topologies(7).items():
 if 7-len(set(x for e in E for x in e))+1!=3 or not bridges(E) or bound(E)<51:continue
 J=bridges(E);W=sum(1<<x for x in J);B=bins(E);j=max(range(len(B)),key=lambda j:len(B[j]));small=prod(raw(tuple(b),W)for i,b in enumerate(B)if i!=j);large=raw(tuple(B[j]),W);R.append((small,large,E,W,B))
R.sort()
with open('incidence-bridge-residual.txt','w')as f,open('incidence-bridge-residual.txt.goal-envelope','w')as q:
 print(7,len(R),file=f);print(len(R),file=q)
 for i,(small,large,E,W,B) in enumerate(R):
  C=[conn(tuple(b),W)for b in B];L=51
  cuts=[]
  for S in range(1,128):
   d=bound(norm(tuple(e for j,e in enumerate(E)if not(S>>j&1))))
   c=(L-1-d)//(d+1)
   if c>=S.bit_count():cuts.append((S,c))
  cuts=[(S,c)for S,c in cuts if not any(Q!=S and Q&S==Q and h>=c for Q,h in cuts)]
  print(prod(C),L,len(B),len(cuts),W,file=f)
  for S,c in cuts:print(S,c,file=f)
  for b in B:print(len(b),*b,file=f)
  Z=envelope(B);print(len(Z),file=q)
  for row in Z:print(*row,file=q)
  print(i,'connected minimal-cap choices',prod(C),'max local',max(C),'prefix raw',small,'max local raw',large,'bins',list(map(len,B)),'bridge mask',W,'projection cuts',len(cuts),flush=True)
