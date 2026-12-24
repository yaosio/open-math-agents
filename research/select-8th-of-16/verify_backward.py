"""Independently check the directed backward proof index in increasing cost.
Published exact small oracles and independently checked Rust contracts are
external assumptions. Every generated upper uses two smaller-cost children."""
import json,collections,struct,sys
from projection_bound import add,reduce,below
from disk_oracle import Oracle,degree_key,iso,normalize
from rank2 import exact_extreme
from backward_contracts import remove_cover
O=Oracle('corpus.sqlite')
db=collections.defaultdict(list)
def get(P,k):
 P,k=normalize(P,k)
 v=exact_extreme(P,k)
 if v is not None:return v
 if len(P)<=12:
  v=O.get(P,k)
  if v is not None:return v
 cand=[v for Q,v in db[degree_key(P,k)] if iso(P,Q)]
 if k==len(P)+1-k:
  T=below(P);cand += [v for Q,v in db[degree_key(T,k)] if iso(T,Q)]
 return min(cand) if cand else None
def put(P,k,v):
 P,k=normalize(P,k);db[degree_key(P,k)].append((P,v))
for f,name,P,k,v in json.load(open('upper-oracle.json')):put(tuple(P),k,v)
source=sys.argv[1] if len(sys.argv)>1 else 'backward-upper.json'
output=sys.argv[2] if len(sys.argv)>2 else 'backward-upper.bin'
A=json.load(open(source));cnt=collections.Counter()
with open(output,'wb') as f:
 for R,k,b,src in sorted(A,key=lambda row:row[2]):
  R=tuple(R)
  if src[0]=='published':
   v=get(R,k);assert v is not None and v<=b
  else:
   _,P,j,v,x,y,S,u,_=src;P=tuple(P);S=tuple(S)
   T=remove_cover(P,x,y)
   assert add(T,x,y)==P and add(T,y,x)==S
   TT,jj=normalize(T,j);assert jj==k and iso(R,TT)
   a=get(P,j);a2=get(S,j)
   assert a is not None and a<=v<b
   assert a2 is not None and a2<=u<b
   assert max(v,u)+1==b
  put(R,k,b);cnt[src[0]]+=1
  f.write(struct.pack('<BBB16H',len(R),k,b,*R,*([0]*(16-len(R)))))
print('verified',len(A),'contracts',dict(cnt))
