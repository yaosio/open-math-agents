"""Focused backward search restricted by necessary reachability from four
4-key tournaments. Every reduced reachable state extends an induced
lower-ideal/upper-filter cut of the initial poset (rank offset included).
This filter only guides generation; every upper proof is still certified
by two children. Reject no original search branch because of this filter.
"""
from backward_contracts import U,cover_edges,remove_cover
from sym_completion import embed
from fast_projection import cuts
from projection_bound import add,induced,below,reduce
from disk_oracle import iso,normalize
from functools import lru_cache
import json,time,collections

quarter=(0,)*16
for w in range(0,16,4):quarter=add(add(add(quarter,w,w+1),w+2,w+3),w,w+2)
templates=collections.defaultdict(list)
for Q,k in [(quarter,8)]+[(induced(quarter,S),k2) for D,Uu,S,k2,c in cuts(quarter,8,3)]:
 Q,k=normalize(Q,k)
 if not any(iso(Q,T) for T in templates[len(Q),k]):templates[len(Q),k].append(Q)
print('templates', {x:len(v) for x,v in templates.items()},flush=True)

def degree_compatible(T,P):
 # Necessary vertex injection by predecessor/successor degree dominance.
 # Polynomial bipartite matching, not expensive subgraph embedding.
 B=below(T);C=below(P);n=len(P)
 candidates=[[j for j in range(n) if T[i].bit_count()<=P[j].bit_count() and B[i].bit_count()<=C[j].bit_count()] for i in range(n)]
 if any(not a for a in candidates):return False
 match=[-1]*n
 def augment(i,seen):
  for j in candidates[i]:
   if j in seen:continue
   seen.add(j)
   if match[j]<0 or augment(match[j],seen):match[j]=i;return True
  return False
 return all(augment(i,set()) for i in sorted(range(n),key=lambda x:len(candidates[x])))

@lru_cache(maxsize=160000)
def reachable(P,k):
 # Use only a necessary template degree criterion. True can be false
 # positive; false excludes from targeted generation, not a proof.
 for T in templates.get((len(P),k),()):
  if degree_compatible(T,P):return True
  if k==len(P)+1-k and degree_compatible(T,below(P)):return True
 return False
@lru_cache(maxsize=200000)
def minimum_prefix(P,k):
 ts=templates.get((len(P),k),())
 if not ts:return 100
 return max(0,len(list(cover_edges(P)))-max(len(list(cover_edges(T))) for T in ts))

U0=U()
for P,k,v,source in json.load(open('backward-upper.json')):U0.insert(tuple(P),k,v,source)
# All earlier rows remain as upper evidence, but only reachable and
# potentially 28-compatible ones seed this frontier.
frontier=[r for r in U0.rows if r[2]+minimum_prefix(r[0],r[1])<=16 and reachable(r[0],r[1])]
print('initial target frontier',len(frontier),'large rows',len(U0.rows),flush=True)
t=time.time();limit=40000;cnt=0
for step in range(10):
 U0.improvements.clear()
 for P,k,v,src in frontier:
  for i,j in cover_edges(P):
   R=remove_cover(P,i,j);RR,kk=normalize(R,k)
   if len(RR)<13 or v+1+minimum_prefix(RR,kk)>16:continue
   if not reachable(RR,kk):continue
   S=add(R,j,i);u,src2=U0.get(S,k)
   if u is None:continue
   b=max(v,u)+1
   if b+minimum_prefix(RR,kk)>16:continue
   if U0.insert(R,k,b,('compare',P,k,v,i,j,S,u,src2)):cnt+=1
  if len(U0.rows)>=limit:break
 # Revisit all reachable records if newly added child bounds can unlock
 # previous comparisons. Prioritize new records plus older same targets.
 print('round',step+1,'new',len(U0.improvements),'total',len(U0.rows),'quarter upper',U0.get(quarter,8)[0],'sec',round(time.time()-t,2),flush=True)
 if not U0.improvements or len(U0.rows)>=limit or (U0.get(quarter,8)[0] or 100)<=16:break
 frontier=[r for r in U0.rows if r[2]+minimum_prefix(r[0],r[1])<=16 and reachable(r[0],r[1])]
json.dump(U0.rows,open('target-backward-upper.json','w'))
