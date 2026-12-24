"""Prioritize smaller exact selection subproblems whose refutations
would exclude many moves in the same 16-key search states. A proposed
target is never a refutation; its full proof is required before reuse."""
import json,collections,time,os,sys
from itertools import combinations
from projection_bound import add,below,bits,induced,static
from disk_oracle import normalize,degree_key
from forward_lower import same
from max_deletion_constraints import lb
from backward_contracts import U
U0=U()
for P,k,v,s in json.load(open('combined-upper.json'))+json.load(open(os.environ.get('SELECTION_UPPER_EXTRA_JSON','checkpoint-round6-upper.json'))):U0.insert(tuple(P),k,v,s)
V=[];buckets=collections.defaultdict(list);C=collections.Counter()
def put(P,k,b,ref):
 key=b,degree_key(P,k)
 for z in buckets[key]:
  r=V[z]
  if same(P,k,tuple(r['P']),r['k']):
   r['refs'].append(ref);return
 z=len(V);buckets[key].append(z)
 V.append(dict(P=P,k=k,b=b,refs=[ref]))
outprefix=os.environ.get('PROJECTION_OUTPUT','projection')
for filename in (sys.argv[1:] or ['prefix-case-38.txt','prefix-case-39.txt','median16-eight-pairs.txt']):
 n,k,b,*P=map(int,open(filename).read().split());P=tuple(P);B=below(P)
 pairs={(x,y) for x,y in combinations(range(n),2) if not((P[x]|B[x])>>y&1)}
 tight=[]
 for u in range(n):
  if P[u] or k==n:continue
  S=((1<<n)-1)^(1<<u);Q=induced(P,S);c=int(not B[u]);v=lb(Q,k)
  if v+c!=b:continue
  idx={x:i for i,x in enumerate(bits(S))}
  tight.append((u,Q,idx,v,c))
  if c==0:pairs={p for p in pairs if u not in p}
 C['tight maximum projections']+=len(tight)
 for x,y in pairs:
  targets=[];excluded=False
  for u,Q,idx,v,c in tight:
   if u in (x,y):continue
   for x0,y0 in [(x,y),(y,x)]:
    W,j=normalize(add(Q,idx[x0],idx[y0]),k);budget=v-1
    lo=max(lb(W,j),static(W,j))
    if lo>budget:excluded=True;break
    up,_=U0.get(W,j)
    if up is not None and up<=budget:continue
    targets.append((W,j,budget,(filename,x,y,u,x0,y0)))
   if excluded:break
  if excluded:C['already excluded']+=1;continue
  for W,j,budget,ref in targets:put(W,j,budget,ref)
 print(filename,'tight',len(tight),'pairs after locks',len(pairs),'targets',len(V),flush=True)
def score(r):
 unique=len({tuple(s[:3]) for s in r['refs']})
 return unique, -(r['b']-max(lb(tuple(r['P']),r['k']),static(tuple(r['P']),r['k']))),-r['b']
order=sorted(range(len(V)),key=lambda i:score(V[i]),reverse=True)
for i in order[:20]:
 r=V[i];print(i,'n,k,b',len(r['P']),r['k'],r['b'],'coverage',score(r)[0],'refs',len(r['refs']),flush=True)
for idx in order[:8]:
 r=V[idx];P=r['P'];open(f'{outprefix}-target-{idx}.txt','w').write(f'{len(P)} {r["k"]} {r["b"]} '+' '.join(map(str,P))+'\n')
json.dump({'targets':V,'order':order},open(outprefix+'-targets.json','w'),separators=(',',':'))
