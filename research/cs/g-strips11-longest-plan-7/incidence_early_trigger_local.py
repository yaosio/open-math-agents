"""Recursive bridge-block bounds, taking advantage of earliest inward
activation. Before each inward event, its core trigger has not yet
become true. Freeze that variable until the last activation-producing
flip, and recurse on the induced smaller incidence partition.
"""
from complement_incidence_topologies import connected_topologies,canon,count
from complement_incidence_refined_count import refined_bound,dag_count
from incidence_bridge_minimal_counts import bridges
from functools import lru_cache
from collections import Counter
import sys
M=[0,1,3,7,15,29,39,127]
RING=[0,1,3,5,7,9,11,50]
RANK2=[0,0,3,7,13,17,22,50]
# Verified raw maximum cases from rank3-core-raw-n4.
# Keep generic bound for the still unchecked fourth core.
RANK3_CORE={((0,0),(0,1),(0,1),(1,1)):10,
 ((0,1),(0,1),(0,1),(1,1)):15,
 ((0,1),(0,1),(0,1),(0,1)):14}
def norm(E):
 if not E:return ()
 S={v for e in E for v in e};m={v:i for i,v in enumerate(sorted(S))}
 return canon(tuple((m[u],m[v])for u,v in E))[0]
def components(E,excluded=frozenset()):
 V=set(x for e in E for x in e)
 while V:
  S={min(V)}
  while True:
   Q=S|{v for i,(u,v) in enumerate(E)if i not in excluded and u in S}|{u for i,(u,v) in enumerate(E)if i not in excluded and v in S}
   if Q==S:break
   S=Q
  V-=S;yield S
@lru_cache(None)
def bound(E):
 if not E:return 0
 E=norm(E);r=len(E)
 comps=list(components(E))
 if len(comps)>1:return min(M[r],sum(bound(norm(tuple((u,v)for u,v in E if u in C)))for C in comps))
 J=bridges(E)
 rank=r-len(set(x for e in E for x in e))+1
 if not J:
  return min(M[r], RING[r]if rank==1 else RANK2[r]if rank==2 else RANK3_CORE.get(E,M[r]))
 val=2*len(J)
 for C in components(E,J):
  B=tuple((u,v)for i,(u,v) in enumerate(E)if i not in J and u in C)
  D=bound(norm(B));val+=D
  for j in J:
   u,v=E[j]
   if u not in C and v not in C:continue
   x=u if u in C else v
   # The inward action has a guard in its attachment bin. Consequently
   # only edges incident to that bin can be the frozen trigger variable.
   incident=[i for i,e in enumerate(B)if x in e]
   P=0 if not incident else min(D,1+max(bound(norm(B[:i]+B[i+1:]))for i in incident))
   val+=P
 return min(M[r],val)
if __name__=='__main__':
 A=connected_topologies(7);cuts=[];already=[];new=[];rest=[]
 for E,a in A.items():
  old=refined_bound(E);b=bound(E);r=7-len(set(x for e in E for x in e))+1
  if old<51:already.append(E)
  elif b<51:new.append((E,a,r,old,b))
  else:rest.append((E,a,r,old,b))
 print('previous',len(already),'new bound extra',len(new),'by rank',Counter(x[2]for x in new),'residual',len(rest),'by rank',Counter(x[2]for x in rest))
 print('Rank3 bridged remaining',sum(x[2]==3 and bool(bridges(x[0]))for x in rest),'bound hist',Counter(x[4]for x in rest if x[2]==3 and bridges(x[0])))
 mass=sum(count(E,a)-dag_count(E,a) for E,a,r,o,b in new)
 print('additional exact labeled graphs excluding conditional DAG overlap',mass)
 for E,a,r,o,b in new:print('CUT rank',r,'old',o,'new',b,'edges',E)
