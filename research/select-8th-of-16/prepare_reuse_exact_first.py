"""Prefer the earliest exact proof source before relation domination.
Do not promote smaller terminal numerical inputs from prior batches.
An assembler must still enforce strict size and stage induction."""
import sys,json,gzip,collections,time
from pathlib import Path
from known_quick import normalize,hashp,same
from static_quick import static
from rank2 import exact_extreme
from chronological_dominance import remember,find,inclusion
from projection_bound import below,bits
source,sources,out=sys.argv[1:];t=time.monotonic();db=collections.defaultdict(list)
def ins(P,k,v,ref):
 P,k=normalize(tuple(P),k);db[hashp(P,k),k].append((P,k,v,ref));remember(P,k,v,ref)
def check(P,Q,f):return f is not None and sorted(f)==list(range(len(P))) and all(Q[f[i]]>>f[j]&1 for i,row in enumerate(P) for j in bits(row))
with gzip.open('median14-globaldom-graph.json.gz','rt')as f:G=json.load(f)
for tag,P,k,v in G['base']:ins(P,k,v,['median-base',tag,P,k,v])
for sid,i,r in G['nodes']:ins(r['P'],r['k'],r['b']+1,['median-node',sid,i])
del G
proofs=[]
for sid,fn in enumerate(Path(sources).read_text().splitlines()):
 target=int(Path(fn.removesuffix('.json')).read_text().split()[1])
 d=json.load(open(fn));A=[]
 for j,r in enumerate(d['nodes']):
  P,k=normalize(tuple(r['P']),r['k']);v=r['b']+1;A.append((P,k,v))
  if len(P)==target and v>0:ins(P,k,v,['source',sid,j])
 proofs.append(A)
print('indexed',len(proofs),'conditional proof sources',len(db),'hash buckets',flush=True)
stats=collections.Counter()
with open(out,'w')as f,gzip.open(out+'.maps.jsonl.gz','wt',compresslevel=3)as mp:
 for z,l in enumerate(open(source)):
  i,n,k,v,*P=map(int,l.split());assert n==len(P);P,k=normalize(tuple(P),k);r=None
  e=exact_extreme(P,k)
  if e is not None and e>=v:r=['extreme',P,k,v]
  elif static(P,k)>=v:r=['static',P,k,v]
  else:
   for Q,j,w,ref in db.get((hashp(P,k),k),()):
    if w>=v and same(P,k,Q,j):r=ref;break
   if r is None:r=find(P,k,v,300)
   if r is None and P==(0,)*len(P) and ((n==15 and ((k==8 and v<=27)or(k==7 and v<=26)))or(n==16 and k==8 and v<=28)):
    r=['derived',n,k,v]
  if r is None:print(i,len(P),k,v,*P,file=f);stats['unresolved']+=1
  else:mp.write(json.dumps([i,r],separators=(',',':'))+'\n');stats[r[0]]+=1
  if (z+1)%100000==0:print('checked',z+1,stats,'sec',round(time.monotonic()-t,1),flush=True)
print('FINAL',stats,'sec',round(time.monotonic()-t,1),flush=True)
