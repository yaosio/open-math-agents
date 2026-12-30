"""Independent exact verification of anchored residual rank cuts and
small forbidden cores within one specified literal candidate pool."""
import json,gzip,sys,itertools as I
W=list(I.product(range(3),repeat=7));N=len(W)
def hd(a,b):return sum(x!=y for x,y in zip(W[a],W[b]))
Pools=json.load(open(sys.argv[1]))
for p in sys.argv[2:]:
 if p.endswith('.gz'):
  with gzip.open(p,'rt') as f:R=[json.loads(l) for l in f if l.strip()]
 else:R=json.load(open(p))
 hist={}
 for q in R:
  S=Pools[q['pool']]['words'];A=q.get('anchor',q.get('words'));fixed='anchor' in q
  assert len(set(A))==len(A) and set(A)<=set(S) and all(hd(a,b)>=3 for a,b in I.combinations(A,2))
  allow=[v for v in S if (not fixed or v not in A) and all(hd(v,a)>=3 or v==a for a in A)]
  c=[0]*N;cost=0
  for V,y in q['dual']:
   assert len(set(V))==len(V) and all(0<=v<N for v in V) and type(y)==int and y>=0 and all(hd(a,b)<=2 for a,b in I.combinations(V,2))
   cost+=y
   for v in V:c[v]+=y
  assert type(q['scale'])==int and q['scale']>0 and cost==q['upper'] and cost<q['scale']*(100-len(A) if fixed else 100)
  assert all(c[v]>=q['scale'] for v in allow)
  hist[len(A)]=hist.get(len(A),0)+1
 print('ALL VERIFIED',p,len(R),'core histogram',hist)
