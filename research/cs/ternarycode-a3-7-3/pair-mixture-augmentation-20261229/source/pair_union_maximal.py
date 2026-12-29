"""Exact dominance: if parent union U⊆V and all 100-codes with at most k
outside V are excluded, the same holds for U. Retain maximal unions within
selected overlap family; no code mixtures enumerated."""
from pathlib import Path
from collections import defaultdict
from itertools import combinations
import json,time,sys
P=[sum(1<<w for w in A) for A in json.load(open('/tmp/a373-recombined-99-codes.json'))][:int(sys.argv[1])];threshold=int(sys.argv[2]);d={}
for i,j in combinations(range(len(P)),2):
 U=P[i]|P[j]
 if U.bit_count()>198-threshold or U.bit_count()==99:continue
 d.setdefault(U,(i,j))
lst=sorted(d,key=int.bit_count,reverse=True);idx=defaultdict(list);M=[];mapping=[];t=time.monotonic()
for U in lst:
 q=U;rare=None
 while q:
  a=q&-q;q-=a;w=a.bit_length()-1
  if rare is None or len(idx[w])<len(idx[rare]):rare=w
  if not idx[w]:break
 parent=-1
 for k in idx[rare]:
  if U&M[k]==U:parent=k;break
 if parent<0:
  parent=len(M);M.append(U);q=U
  while q:
   a=q&-q;q-=a;idx[a.bit_length()-1].append(parent)
 mapping.append(parent)
assert all(U&M[k]==U for U,k in zip(lst,mapping))
print('eligible distinct unions',len(lst),'maximal',len(M),'dominated',len(lst)-len(M),'elapsed',time.monotonic()-t)
out=Path(f'/tmp/a373-maximal-pair-unions-{len(P)}-{threshold}.json');json.dump(dict(maximal=[d[u] for u in M],coverage=[(d[u],k) for u,k in zip(lst,mapping)]),out.open('w'))
