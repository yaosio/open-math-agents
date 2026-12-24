"""Reuse already reconstructed proof nodes on lower strata. New
same-size dependencies of these sources are only from the independently
verified median graph. A ref to another reconstructed source therefore
requires later strict size induction; it is not an unconditional fact."""
import sys,json,gzip,collections,time
from pathlib import Path
from known_quick import normalize
from static_quick import static
from rank2 import exact_extreme
from chronological_dominance import remember,find
from projection_bound import matching_cost,TABLE,bits
t=time.monotonic()
with gzip.open('median14-globaldom-graph.json.gz','rt')as f:G=json.load(f)
for tag,P,k,v in G['base']:
 p,j=normalize(tuple(P),k);remember(p,j,v,['median-base',tag,P,k,v])
for sid,i,r in G['nodes']:
 p,j=normalize(tuple(r['P']),r['k']);remember(p,j,r['b']+1,['median-node',sid,i])
del G
rows=[];maps=[];stats=collections.Counter()
for l in open(sys.argv[1]):
 i,n,k,v,*P=map(int,l.split());P,k=normalize(tuple(P),k)
 e=exact_extreme(P,k)
 if e is not None and e>=v:maps.append([i,['extreme',P,k,v]]);stats['analytic']+=1;continue
 if static(P,k)>=v:maps.append([i,['static',P,k,v]]);stats['analytic']+=1;continue
 r=find(P,k,v,200)
 if r is not None:maps.append([i,r]);stats['median']+=1;continue
 if P==(0,)*len(P) and ((n==15 and ((k==8 and v<=27)or(k==7 and v<=26)))or(n==16 and k==8 and v<=28)):
  maps.append([i,['derived',n,k,v]]);stats['derived']+=1;continue
 rows.append((i,P,k,v))
print('median reuse',stats,'remaining',len(rows),'sec',round(time.monotonic()-t,1),flush=True)
N=0
for sid,fn in enumerate(Path(sys.argv[2]).read_text().splitlines()):
 d=json.load(open(fn))
 for j,r in enumerate(d['nodes']):
  P,k=normalize(tuple(r['P']),r['k']);v=r['b']+1
  if v>0:remember(P,k,v,['stratum-node',sid,j]);N+=1
 if sid%20==0:print('indexed',sid,N,'sec',round(time.monotonic()-t,1),flush=True)
print('indexed all',N,flush=True)
with open(sys.argv[3],'w')as f:
 for count,(i,P,k,v) in enumerate(rows):
  r=find(P,k,v,200)
  if r is not None:maps.append([i,r]);stats['stratum']+=1
  else:print(i,len(P),k,v,*P,file=f);stats['unresolved']+=1
  if count%20000==0:print('checked',count,stats,'sec',round(time.monotonic()-t,1),flush=True)
with gzip.open(sys.argv[3]+'.maps.gz','wt')as f:json.dump(maps,f,separators=(',',':'))
print('FINAL',stats,'sec',round(time.monotonic()-t,1),flush=True)
