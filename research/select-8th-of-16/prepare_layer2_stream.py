"""Disk-streamed lower-contract reuse; candidate matches still require
explicit verified inclusion at graph assembly. References into the newly
reconstructed strata retain their strictly-smaller-input obligations."""
import sys,json,gzip,collections,time,os
from pathlib import Path
from known_quick import normalize
from static_quick import static
from rank2 import exact_extreme
from chronological_dominance import remember,find
t=time.monotonic();source,files,out=sys.argv[1:]
with gzip.open('median14-globaldom-graph.json.gz','rt')as f:G=json.load(f)
for tag,P,k,v in G['base']:
 p,j=normalize(tuple(P),k);remember(p,j,v,['median-base',tag,P,k,v])
for sid,i,r in G['nodes']:
 p,j=normalize(tuple(r['P']),r['k']);remember(p,j,r['b']+1,['median-node',sid,i])
del G
stats=collections.Counter();tmp=out+'.pending'
with gzip.open(out+'.maps.jsonl.gz','wt',compresslevel=3)as mp,open(tmp,'w')as pending:
 for z,l in enumerate(open(source)):
  i,n,k,v,*P=map(int,l.split());P,k=normalize(tuple(P),k)
  e=exact_extreme(P,k);r=None
  if e is not None and e>=v:r=['extreme',P,k,v];stats['analytic']+=1
  elif static(P,k)>=v:r=['static',P,k,v];stats['analytic']+=1
  else:
   r=find(P,k,v,160)
   if r is not None:stats['median']+=1
   elif P==(0,)*len(P) and ((n==15 and ((k==8 and v<=27)or(k==7 and v<=26)))or(n==16 and k==8 and v<=28)):
    r=['derived',n,k,v];stats['derived']+=1
  if r is not None:mp.write(json.dumps([i,r],separators=(',',':'))+'\n')
  else:print(i,len(P),k,v,*P,file=pending);stats['pending']+=1
  if (z+1)%100000==0:print('median processed',z+1,stats,'sec',round(time.monotonic()-t,1),flush=True)
 pending.flush()
 print('median reuse complete',stats,flush=True)
 N=0
 for sid,fn in enumerate(Path(files).read_text().splitlines()):
  d=json.load(open(fn))
  for j,r in enumerate(d['nodes']):
   P,k=normalize(tuple(r['P']),r['k']);v=r['b']+1
   if v>0:remember(P,k,v,['stratum-node',sid,j]);N+=1
  if sid%20==0:print('indexed',sid,N,'sec',round(time.monotonic()-t,1),flush=True)
 print('indexed all',N,flush=True)
 with open(out,'w')as f:
  for count,l in enumerate(open(tmp)):
   i,n,k,v,*P=map(int,l.split());P=tuple(P)
   r=find(P,k,v,160)
   if r is not None:mp.write(json.dumps([i,r],separators=(',',':'))+'\n');stats['stratum']+=1
   else:f.write(l);stats['unresolved']+=1
   if (count+1)%100000==0:print('stratum processed',count+1,stats,'sec',round(time.monotonic()-t,1),flush=True)
print('FINAL',stats,'sec',round(time.monotonic()-t,1),flush=True)
