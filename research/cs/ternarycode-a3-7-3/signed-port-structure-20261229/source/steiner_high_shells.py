"""Extract 80 STS(15) from public GAP Loops catalogue. Degree 28/27
root shells correspond to distinguished-point complete/one-block-deleted
STS. Check all distinguished points, all deletions, literal Hamming distances.
Source: https://raw.githubusercontent.com/gap-packages/loops/master/data/steiner.tbl
"""
from pathlib import Path
from itertools import combinations,product
import re,hashlib,json,numpy as np
p=Path('../scratch-cache/steiner.tbl');raw=p.read_bytes();print('catalog sha256',hashlib.sha256(raw).hexdigest(),flush=True)
s=raw.decode();s=s[s.index('# order 16'):]
T=[]
for m in re.finditer(r'\[\s*"([0-9a-e]+)"\s*,\s*"([0-9a-e]+)"\s*,\s*"([0-9a-e]+)"\s*\]',s):
 t=[tuple(int(x,16) for x in w) for w in zip(*m.groups())]
 assert len(t)==35 and len(set(t))==35 and all(len(set(x))==3 for x in t)
 assert sorted(e for x in t for e in combinations(sorted(x),2))==list(combinations(range(15),2))
 T.append(t)
assert len(T)==80
A={28:[],27:[]};allcount={28:0,27:0};S={28:set(),27:set()}
for i,t in enumerate(T):
 for x in range(15):
  pairs=sorted(tuple(sorted(set(e)-{x})) for e in t if x in e)
  assert len(pairs)==7
  port={v:(j,c+1) for j,e in enumerate(pairs) for c,v in enumerate(e)}
  words=[]
  for e in t:
   if x in e:continue
   w=[0]*7
   for v in e:
    j,c=port[v];assert w[j]==0;w[j]=c
   words.append(tuple(w))
  assert len(words)==28
  bad=[(a,b) for a,b in combinations(range(28),2) if sum(u!=v for u,v in zip(words[a],words[b]))<3]
  if not bad:
   allcount[28]+=1;Q=tuple(sorted(words));S[28].add(Q);A[28].append((i,x,-1))
  for j in range(28):
   if all(j in e for e in bad):
    allcount[27]+=1;Q=tuple(sorted(w for k,w in enumerate(words) if k!=j));S[27].add(Q);A[27].append((i,x,j))
print('valid labelled input cases',allcount,'distinct normalized by sorted point pairs',{k:len(v) for k,v in S.items()},flush=True)
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8)
for d in (28,27):
 sizes=[];bins=[]
 for q in S[d]:
  # allowed extension words distance >=3 from every shell word and root.
  z=np.array(((0,)*7,)+q,dtype=np.int8);good=np.all(np.count_nonzero(F[:,None,:]!=z[None,:,:],axis=2)>=3,axis=1)
  U=F[good];sizes.append(len(U));b=min(len({tuple(w[k] for k in K) for w in U}) for K in combinations(range(7),5));bins.append(b)
 print('d',d,'residual count min/max', (min(sizes),max(sizes)) if sizes else None,'min 5coord bins', (min(bins),max(bins)) if bins else None,'excluded capacity',sum(x<100-(d+1) for x in bins),flush=True)
 Path(f'/tmp/a373-steiner-shells-{d}.json').write_text(json.dumps(sorted(S[d])))
