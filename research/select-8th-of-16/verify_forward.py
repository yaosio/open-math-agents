"""Check forward lower certificates in decreasing bound order. External
assumptions: published antichain lower bounds and independently checked
backward-upper proof index. Every symmetric step or opposite-upper
step is checked against its parent relation and exact isomorphism."""
import json,collections,struct,sys
from projection_bound import add,below,TABLE
from disk_oracle import normalize,degree_key,iso
from backward_contracts import U
from forward_lower import same
U0=U()
upperfile=sys.argv[1] if len(sys.argv)>1 else 'backward-upper.json'
for P,k,v,src in json.load(open(upperfile)):U0.insert(tuple(P),k,v,src)
L=collections.defaultdict(list)
def get(P,k):
 P,k=normalize(P,k)
 a=[v for Q,j,v in L[degree_key(P,k)] if same(P,k,Q,j)]
 if k==len(P)+1-k:a += [v for Q,j,v in L[degree_key(below(P),k)] if same(P,k,Q,j)]
 return max(a) if a else None
source=sys.argv[2] if len(sys.argv)>2 else 'forward-lower.json'
output=sys.argv[3] if len(sys.argv)>3 else 'forward-lower.bin'
A=json.load(open(source));cnt=collections.Counter()
with open(output,'wb') as f:
 for Q,k,b,src in sorted(A,key=lambda r:-r[2]):
  Q=tuple(Q)
  if src[0]=='published antichain':
   _,n,j=src;assert n==len(Q) and k==j and not any(Q) and b==TABLE[n][k-1]
  else:
   _,P,j,v,x,y,*rest=src;P=tuple(P)
   h=get(P,j);assert h is not None and h>=v==b+1
   A,a=normalize(add(P,x,y),j);B,c=normalize(add(P,y,x),j)
   if src[0]=='symmetric':
    assert same(A,a,B,c) and same(Q,k,A,a)
   else:
    direction,W,w,u,source=rest;W=tuple(W)
    if direction==0:assert same(W,w,A,a) and same(Q,k,B,c)
    else:assert same(W,w,B,c) and same(Q,k,A,a)
    actual,_=U0.get(W,w)
    assert actual is not None and actual<=u<b
  # Cross-check any already-known upper, independently of proof path.
  v,_=U0.get(Q,k);assert v is None or b<=v,(Q,k,b,v)
  L[degree_key(Q,k)].append((Q,k,b));cnt[src[0]]+=1
  f.write(struct.pack('<BBB16H',len(Q),k,b,*Q,*([0]*(16-len(Q)))))
print('verified',sum(cnt.values()),dict(cnt))
