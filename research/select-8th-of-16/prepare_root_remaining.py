"""Prepare the unresolved root lower contracts after reuse of the
independent 14-key proof. Every proposed reduction is a known sound
projection/renaming/opening rule; numeric table values guide only
which antichain contract to request, never count as final proof."""
import sys,json,gzip,collections,time
from known_quick import normalize,same,hashp
from static_quick import static
from projection_bound import matching_cost,TABLE,bits
from rank2 import exact_extreme
from chronological_dominance import remember,find
t=time.monotonic()
with gzip.open('median14-globaldom-graph.json.gz','rt')as f:G=json.load(f)
for tag,P,k,v in G['base']:
 p,j=normalize(tuple(P),k);remember(p,j,v,['base',tag,P,k,v])
for sid,i,r in G['nodes']:
 p,j=normalize(tuple(r['P']),r['k']);remember(p,j,r['b']+1,['node',sid,i])
openings=collections.defaultdict(list)
for n in range(8,17):
 for P,t0,path in json.load(open(f'symmetric-{n}.json')):
  P=tuple(P)
  # Key depends on rank; use explicit exact matching after lookup.
  for k in range(1,(n+1)//2+1):
   openings[hashp(P,k),k].append((P,t0,path))
def lookup(P,k,v):
 e=exact_extreme(P,k)
 if e is not None and e>=v:return ['analytic','extreme',P,k,v]
 if static(P,k)>=v:return ['analytic','static',P,k,v]
 r=find(P,k,v,160)
 if r is not None:return ['median-proof',r]
 if P==(0,)*len(P) and len(P)==15 and ((k==8 and v<=27)or(k==7 and v<=26)):
  return ['derived15',k,v]
 return None
needed={};maps=[];counts=collections.Counter()
for l in open(sys.argv[1]):
 i,n,k,v,*P=map(int,l.split());P,k=normalize(tuple(P),k)
 r=lookup(P,k,v)
 if r:counts[r[0]]+=1;maps.append([i,r]);continue
 path=None;Q=P;t0=0
 c=matching_cost(P)
 if c and TABLE[len(P)][k-1]>=v+c:
  Q=P;path=[(x,y)for x,row in enumerate(P)for y in bits(row)];t0=c
 elif n>=13:
  for q,j,path0 in openings.get((hashp(P,k),k),()):
   if TABLE[len(P)][k-1]>=v+j and same(P,k,q,k):
    if path is None or j<t0:Q=q;path=path0;t0=j
 if path is not None:
  P0=(0,)*len(P);u=v+t0;r=lookup(P0,k,u)
  if r:
   counts['opening-'+r[0]]+=1;maps.append([i,['opening',Q,k,v,path,r]]);continue
  key=P0,k;needed[key]=max(needed.get(key,0),u);maps.append([i,['opening-target',Q,k,v,path,P0,k,u]]);counts['opening-target']+=1
 else:
  key=P,k;needed[key]=max(needed.get(key,0),v);maps.append([i,['target',P,k,v]]);counts['target']+=1
with open(sys.argv[2],'w')as f:
 for i,((P,k),v) in enumerate(sorted(needed.items(),key=lambda a:(len(a[0][0]),a[0][1],a[1],a[0][0]))):print(i,len(P),k,v,*P,file=f)
with gzip.open(sys.argv[2]+'.maps.gz','wt')as f:json.dump(maps,f,separators=(',',':'))
print('root remaining',counts,'unique target states',len(needed),'sec',time.monotonic()-t,flush=True)
