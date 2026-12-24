"""Bidirectional propagation of known lower bounds through certified upper
contracts. Bellman inequality: if V(P)>=b, and an outcome of C has
V<=b-2, its other outcome needs >=b-1. Also propagate when outcomes
are isomorphic (including legal rank reduction and order duality).
All exact/upper values are published or checked backward certificates.
"""
import json,time,heapq,collections,sys
from itertools import combinations
from projection_bound import add,below,TABLE
from disk_oracle import normalize,degree_key,iso
from backward_contracts import U

def same(P,k,Q,j):
 if len(P)!=len(Q) or k!=j:return False
 if degree_key(P,k)==degree_key(Q,j) and iso(P,Q):return True
 return k==len(P)+1-k and degree_key(below(P),k)==degree_key(Q,j) and iso(below(P),Q)

class Lower:
 def __init__(self,limit):
  self.b=collections.defaultdict(list);self.rows=[];self.heap=[];self.serial=0;self.limit=limit
 def put(self,P,k,v,src):
  P,k=normalize(P,k);n=len(P)
  if n<=12 or v<7:return False
  key=degree_key(P,k)
  for R in self.b[key]:
   if same(P,k,R[0],R[1]):
    if R[2]>=v:return False
    R[2]=v;R[3]=src
    self.serial+=1;heapq.heappush(self.heap,(-v,self.serial,R));return True
  if len(self.rows)>=self.limit:return False
  R=[P,k,v,src];self.rows.append(R);self.b[key].append(R);self.serial+=1
  heapq.heappush(self.heap,(-v,self.serial,R));return True

if __name__=='__main__':
 U0=U()
 upperfile=sys.argv[1] if len(sys.argv)>1 else 'backward-upper.json'
 for P,k,v,src in json.load(open(upperfile)):U0.insert(tuple(P),k,v,src)
 size=int(sys.argv[2]) if len(sys.argv)>2 else 12000
 target=tuple(map(int,sys.argv[3].split(','))) if len(sys.argv)>3 and sys.argv[3]!='all' else None
 output=sys.argv[4] if len(sys.argv)>4 else 'forward-lower.json'
 duration=int(sys.argv[5]) if len(sys.argv)>5 else 100
 L=Lower(size);t=time.time();counts=collections.Counter()
 for n in range(13,17):
  # Relevant ranks for median of 16 and its small-cut projections:
  for k in range(max(1,n-9),min(8,(n+1)//2)+1):
   if target is None or (n,k)==target:L.put((0,)*n,k,TABLE[n][k-1],('published antichain',n,k))
 processed=0
 while L.heap and len(L.rows)<L.limit and time.time()-t<duration:
  neg,_,row=heapq.heappop(L.heap);P,k,v,source=row
  if -neg!=v:continue
  processed+=1
  B=below(P)
  for x,y in combinations(range(len(P)),2):
   if (P[x]|B[x])>>y&1:continue
   A,a=normalize(add(P,x,y),k);C,c=normalize(add(P,y,x),k)
   if same(A,a,C,c):
    if L.put(A,a,v-1,('symmetric',P,k,v,x,y)):counts['symmetric']+=1
    continue
   for W,w,Z,z,direction in [(A,a,C,c,0),(C,c,A,a,1)]:
    if len(Z)<=12:continue
    upper,src=U0.get(W,w)
    if upper is not None and upper<v-1:
     if L.put(Z,z,v-1,('other upper',P,k,v,x,y,direction,W,w,upper,src)):counts['other upper']+=1
  if processed%200==0:print('processed',processed,'states',len(L.rows),'heap',len(L.heap),dict(counts),'sec',round(time.time()-t,1),flush=True)
 print('done processed',processed,'states',len(L.rows),'heap',len(L.heap),dict(counts),'sec',round(time.time()-t,1),flush=True)
 json.dump(L.rows,open(output,'w'))
