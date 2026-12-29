"""Exact colored-graph equivalence of all surviving full-fiber-repair masks.
Vertices are eligible new words; edge labels conflict, same tail, or both.
A graph isomorphism preserves all distance restrictions and per-tail full count.
"""
from full_fiber_repair import *
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys,numpy as np
def graph(ids):
 P=F[ids];D=np.count_nonzero(P[:,None]!=P[None,:],axis=2);tail=TAIL[ids]
 G=((D<3).astype(np.int8)+2*(tail[:,None]==tail[None,:])).astype(np.int8);np.fill_diagonal(G,0)
 return G
def signature(G):
 n=len(G);colors=np.zeros(n,dtype=np.int32)
 for j in range(n):
  C=int(np.count_nonzero(G[j]==1));S=int(np.count_nonzero(G[j]==2));B=int(np.count_nonzero(G[j]==3));colors[j]=C*4096+S*64+B
 for _ in range(n):
  vals=[(int(colors[i]),tuple(sorted((int(a),int(colors[j])) for j,a in enumerate(G[i]) if a))) for i in range(n)]
  # Stable label mapping independently across a graph.
  ct={v:i for i,v in enumerate(sorted(set(vals)))};new=np.array([ct[v] for v in vals])
  if len(set(new))==len(set(colors)):colors=new;break
  colors=new
 sig=tuple((int(c),int(sum(colors==c)),tuple(sorted((int(G[i,j]),int(colors[j])) for j in range(n) if G[i,j]))) for c in sorted(set(colors)) for i in [int(np.flatnonzero(colors==c)[0])])
 return sig,colors
def iso(A,ca,B,cb):
 if len(A)!=len(B):return None
 n=len(A);opts=[set(np.flatnonzero(cb==c).tolist()) for c in ca];r={};used=set()
 def dfs():
  if len(r)==n:return list(r[i] for i in range(n))
  k=-1;best=None
  for i in range(n):
   if i in r:continue
   o=[j for j in opts[i]-used if all(A[i,a]==B[j,b] for a,b in r.items())]
   if not o:return None
   if best is None or len(o)<len(best):k=i;best=o
   if len(best)==1:break
  for j in best:
   r[k]=j;used.add(j);z=dfs()
   if z is not None:return z
   del r[k];used.remove(j)
  return None
 z=dfs()
 if z is not None:assert np.array_equal(A,B[np.ix_(z,z)])
 return z
if __name__=='__main__':
 k=int(sys.argv[1]);classes=[];bucket=defaultdict(list);records=[];t=time.monotonic()
 for name,cc,A,blocks,grp in prepare():
  f=Path(f'/tmp/a373-fiber-seed-{name}.k{k}.survive')
  if not f.exists():continue
  bx=np.array(blocks,dtype=np.uint64)
  for line in f.read_text().splitlines():
   mask,cap=map(int,line.split());ids=np.flatnonzero((bx & np.uint64(((1<<33)-1)^mask))==0).tolist();G=graph(ids);sig,colors=signature(G);key=(len(ids),sig);q=None
   for j in bucket[key]:
    q=iso(G,colors,classes[j][2],classes[j][3])
    if q is not None:records.append(dict(seed=name,mask=mask,rep=j,mapping=q));break
   if q is None:
    j=len(classes);classes.append((name,mask,G,colors));bucket[key].append(j);records.append(dict(seed=name,mask=mask,rep=j,mapping=list(range(len(ids)))))
   if len(records)%500==0:print('processed',len(records),'classes',len(classes),'sec',time.monotonic()-t,flush=True)
 print('all',len(records),'classes',len(classes),'seconds',time.monotonic()-t,flush=True)
 json.dump(dict(representatives=[dict(seed=a,mask=b,words=len(c)) for a,b,c,d in classes],records=records),open(f'/tmp/a373-fiber-repair{k}-graph-orbits.json','w'))
