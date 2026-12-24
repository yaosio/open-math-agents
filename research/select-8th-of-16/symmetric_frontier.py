"""Outcome-independent prefix search under simultaneous tight cuts.
If frontier empties, any feasible algorithm must branch asymmetrically
before that depth (within our notion of isomorphic reduced outcomes).
It is not a proof that arbitrary algorithms fail.
"""
import json,collections,time,sys
from itertools import combinations
from projection_bound import add,below,bits,induced,static,solved,TABLE
from disk_oracle import normalize,degree_key
from fast_projection import cuts
from max_deletion_constraints import lb
from forward_lower import same
from backward_contracts import U
U0=U()
for P,k,v,src in json.load(open('combined-upper.json')):U0.insert(tuple(P),k,v,src)

def allowed(P,k,b,M):
 n=len(P);B=below(P)
 if static(P,k)>b or lb(P,k)>b:return set()
 pairs=set((i,j) for i,j in combinations(range(n),2) if not((P[i]|B[i])>>j&1))
 for D,Uu,S,k2,c in cuts(P,k,M):
  if TABLE[S.bit_count()][min(k2,S.bit_count()+1-k2)-1]+c<b:continue
  Q=induced(P,S);v=lb(Q,k2)
  if v+c>b:return set()
  if v+c!=b:continue
  X=sum(1<<i for i in bits(D) if not(P[i]&~Uu));Y=sum(1<<i for i in bits(Uu) if not(B[i]&~D))
  index={x:i for i,x in enumerate(bits(S))}
  for a,z in list(pairs):
   m=(1<<a)|(1<<z);bad=False
   if m&S==m:
    x,y=index[a],index[z]
    bad=lb(add(Q,x,y),k2)>v-1 or lb(add(Q,y,x),k2)>v-1
   elif m&D==m:bad=m&X!=m
   elif m&Uu==m:bad=m&Y!=m
   elif m&D and m&Uu:bad=True
   elif m&D:bad=not(m&X)
   elif m&Uu:bad=not(m&Y)
   if bad:pairs.remove((a,z))
  if not pairs:return set()
 return pairs

if __name__=='__main__':
 M=int(sys.argv[1]) if len(sys.argv)>1 else 2
 frontier=[((0,)*16,8,[])];t=time.time()
 for depth in range(29):
  nxt=collections.defaultdict(list);counts=collections.Counter()
  for P,k,path in frontier:
   b=28-depth
   v,src=U0.get(P,k)
   if solved(P,k) or (v is not None and v<=b):
    print('FOUND symmetric prefix upper (conditional)',depth,P,k,b,v,path,flush=True);sys.exit(0)
   pairs=allowed(P,k,b,M)
   if not pairs:counts['refuted']+=1;continue
   nsym=0
   for i,j in pairs:
    A,a=normalize(add(P,i,j),k);B,bb=normalize(add(P,j,i),k)
    if not same(A,a,B,bb):continue
    nsym+=1;key=degree_key(A,a)
    if not any(same(A,a,Q,q) for Q,q,_ in nxt[key]):nxt[key].append((A,a,path+[(i,j,P,k)]))
   if not nsym:counts['must branch asymmetrically next']+=1
   counts['sym moves']+=nsym
  new=[r for v in nxt.values() for r in v]
  print('depth',depth,'states',len(frontier),'next',len(new),dict(counts),'sec',round(time.time()-t,2),flush=True)
  frontier=new
  if not frontier:print('NO remaining viable symmetric prefix at depth',depth+1,flush=True);break
  if len(frontier)>20000 or time.time()-t>120:print('unknown resource limit',flush=True);break
