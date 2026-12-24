"""The repaired last buffer introduces a few additional targets and
changes the greedy dominance representatives. Reuse intact already
computed conditional second-stratum proofs with explicitly checked
relation embeddings instead of repeating the completed batches."""
import json,gzip,collections,time,glob
from pathlib import Path
from known_quick import normalize
from chronological_dominance import remember,find,inclusion
from projection_bound import below,bits
t=time.monotonic()
files=sorted(glob.glob('root-second-strata/n*.json'));Path('root-second-old-sources.txt').write_text('\n'.join(files)+'\n')
proofs=[]
for sid,fn in enumerate(files):
 inp=Path(fn.removesuffix('.json'));target=int(inp.read_text().split()[1])
 d=json.load(open(fn));A=[]
 for j,r in enumerate(d['nodes']):
  P,k=normalize(tuple(r['P']),r['k']);v=r['b']+1;A.append((P,k,v))
  if len(P)==target and v>0:remember(P,k,v,[sid,j])
 proofs.append(A)
stats=collections.Counter()
with open('root-second-correction-expanded.txt','w')as f,gzip.open('root-second-fixed-expanded.maps.gz','wt')as maps:
 for l in open('root-layer2-fixed-pruned.txt'):
  tag,*rest=l.split()
  if tag!='KEEP':continue
  i,n,k,v,*P=map(int,rest);P,k=normalize(tuple(P),k)
  ref=find(P,k,v,1000)
  if ref is None:print(i,len(P),k,v,*P,file=f);stats['new']+=1;continue
  Q,h,w=proofs[ref[0]][ref[1]];assert h==k and w>=v
  perm=inclusion(P,Q);rev=False
  if perm is None and 2*k==len(P)+1:perm=inclusion(below(P),Q);rev=True
  R=below(P)if rev else P
  assert perm is not None and sorted(perm)==list(range(len(P))) and all(Q[perm[x]]>>perm[y]&1 for x,row in enumerate(R)for y in bits(row))
  maps.write(json.dumps([i,ref,rev,perm],separators=(',',':'))+'\n');stats['reused']+=1
print('VERIFIED fixed-target coverage',stats,'sec',round(time.monotonic()-t,1))
