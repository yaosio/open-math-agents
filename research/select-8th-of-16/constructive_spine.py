"""Proof-directed constructive search: extend a single unresolved spine
from a target state. At each comparison either outcomes are equivalent,
or one branch already has a certified upper within budget. If an entire
spine reaches a certified upper, combine its joins into an algorithm.
This deliberately avoids branching into two simultaneous unknowns;
failure is not a lower bound. Uses verified large upper/lower indexes.
"""
import json,collections,heapq,time,sys
from functools import lru_cache
from itertools import combinations
from projection_bound import add,below,static
from disk_oracle import normalize,degree_key
from forward_lower import same
from backward_contracts import U
from probe_runnerup import runner
U0=U()
upperfile=sys.argv[2] if len(sys.argv)>2 else 'backward-upper.json'
for P,k,v,src in json.load(open(upperfile)):U0.insert(tuple(P),k,v,src)
L=collections.defaultdict(list)
for P,k,v,src in json.load(open('forward-lower.json')):L[degree_key(tuple(P),k)].append((tuple(P),k,v))
@lru_cache(maxsize=100000)
def upper(P,k):return U0.get(P,k)
@lru_cache(maxsize=100000)
def lower(P,k):
 p=degree_key(P,k);v=static(P,k)
 for Q,j,u in L.get(p,()):
  if same(P,k,Q,j):v=max(v,u)
 if k==len(P)+1-k:
  for Q,j,u in L.get(degree_key(below(P),k),()):
   if same(P,k,Q,j):v=max(v,u)
 return v

def search(P,k,b,limit=12000,seconds=100):
 P,k=normalize(P,k)
 Q=[];seen=collections.defaultdict(list);serial=0;counts=collections.Counter();t=time.time()
 def put(P,k,b,path):
  nonlocal serial
  if b<0 or lower(P,k)>b:counts['lower pruned']+=1;return None
  v,src=upper(P,k)
  if v is not None and v<=b:return [path,(P,k,b,v,src)]
  key=degree_key(P,k)
  if any(z>=b and same(P,k,R,j) for R,j,z in seen[key]):return None
  seen[key].append((P,k,b));serial+=1
  gap=v-b if v is not None else 20
  heapq.heappush(Q,(gap,b,serial,P,k,path))
  return None
 a=put(P,k,b,[])
 if a:return a
 processed=0
 while Q and processed<limit and time.time()-t<seconds:
  _,budget,_,P,k,path=heapq.heappop(Q);processed+=1
  if budget<=0:continue
  B=below(P)
  for x,y in combinations(range(len(P)),2):
   if (P[x]|B[x])>>y&1:continue
   A,a=normalize(add(P,x,y),k);C,c=normalize(add(P,y,x),k)
   if same(A,a,C,c):
    result=put(A,a,budget-1,path+[(P,k,budget,x,y,'symmetric',A,a)])
    if result:return result
    counts['symmetric']+=1
    continue
   for easy,z,hard,w,orientation in [(A,a,C,c,0),(C,c,A,a,1)]:
    ub,src=upper(easy,z)
    if ub is None or ub>budget-1:continue
    result=put(hard,w,budget-1,path+[(P,k,budget,x,y,'easy side',orientation,easy,z,ub,src,hard,w)])
    if result:return result
    counts['easy']+=1
  if processed%100==0:print('processed',processed,'frontier',len(Q),'visited',serial,'best gap',Q[0][0] if Q else '-',dict(counts),'seconds',round(time.time()-t,2),flush=True)
 print('unknown processed',processed,'frontier',len(Q),'visited',serial,dict(counts),'seconds',round(time.time()-t,2),flush=True)
 return None
if __name__=='__main__':
 mode=sys.argv[1] if len(sys.argv)>1 else 'root'
 P=(0,)*16;k=8;b=28
 if mode=='quarter':
  for w in range(0,16,4):P=add(add(add(P,w,w+1),w+2,w+3),w,w+2)
  b=16
 out=search(P,k,b)
 if out:
  json.dump(out,open(f'{mode}-spine-certificate.json','w'),indent=1)
  print('FOUND conditional constructive spine',len(out[0]),'steps',out[1],flush=True)
