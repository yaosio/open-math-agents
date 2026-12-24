"""Constructive 16-key search guided by compatible 15-key optimal
projected upper strategies. A move scores one point for each maximal-key
deletion for which both projected outcomes already fit the residual
budget. Unknown moves are not refuted. A found YES produces a checkable
DAG; a blocked/limited search is only a heuristic failure."""
import json,time,collections,sys,os
from functools import lru_cache
from itertools import combinations
from projection_bound import add,below,bits,induced,static,TABLE,solved
from disk_oracle import normalize,degree_key
from forward_lower import same
from max_deletion_constraints import lb
from backward_contracts import U
U0=U()
for P,k,v,s in json.load(open('combined-upper.json'))+json.load(open(os.environ.get('SELECTION_UPPER_EXTRA_JSON','checkpoint-round4-upper.json'))):U0.insert(tuple(P),k,v,s)
@lru_cache(maxsize=150000)
def upper(P,k):
 if solved(P,k):return 0
 v,_=U0.get(P,k);n=len(P);fallback=TABLE[n][k-1] if n<16 else (29 if k==8 else 28 if k==7 else n*(n-1)//2)
 return fallback if v is None else min(fallback,v)
@lru_cache(maxsize=100000)
def lower(P,k):return max(lb(P,k),static(P,k))
def child(P,k,x,y):return normalize(add(P,x,y),k)
def candidate_moves(P,k,b):
 B=below(P);n=len(P);moves=[]
 for x,y in combinations(range(n),2):
  if (P[x]|B[x])>>y&1:continue
  A,a=child(P,k,x,y);C,c=child(P,k,y,x)
  if lower(A,a)>b-1 or lower(C,c)>b-1:continue
  ua,uc=upper(A,a),upper(C,c)
  moves.append([x,y,A,a,C,c,ua,uc,0,0])
 if n<16:return sorted(moves,key=lambda r:(max(r[6],r[7]),min(r[6],r[7])))
 for u in range(n):
  if P[u] or not B[u]:continue # zero-charge forced maximum
  S=((1<<n)-1)^(1<<u);Q=induced(P,S)
  if lb(Q,k)!=b:continue # only exact tight projected budgets
  idx={i:j for j,i in enumerate(bits(S))}
  for r in moves:
   x,y=r[:2]
   if u==x or u==y:r[9]+=1;continue # forbidden skipped comparison
   A,a=child(Q,k,idx[x],idx[y]);C,c=child(Q,k,idx[y],idx[x])
   if lb(A,a)>b-1 or lb(C,c)>b-1:r[9]+=1
   elif upper(A,a)<=b-1 and upper(C,c)<=b-1:r[8]+=1
 moves=[r for r in moves if not r[9]]
 return sorted(moves,key=lambda r:(max(0,max(r[6],r[7])-(b-1)),-r[8],min(r[6],r[7])))
def run(P,k,b,seconds=120,limit=3000,width=4):
 nodes=[];known={};failed=set();t=time.time();C=collections.Counter()
 def sub(P,k,b):
  key=(P,k,b)
  if key in known:return known[key]
  if key in failed:return None
  if upper(P,k)<=b:
   i=len(nodes);nodes.append({'P':P,'k':k,'b':b});known[key]=i;C['upper leaf']+=1;return i
  if lower(P,k)>b or b<=0:return None
  if time.time()-t>seconds or C['expanded']>=limit:return None
  C['expanded']+=1
  moves=candidate_moves(P,k,b)
  if C['expanded']==1:print('root moves',[(r[0],r[1],r[6],r[7],r[8]) for r in moves],flush=True)
  if C['expanded']%50==0:print('expanded',C['expanded'],'nodes',len(nodes),'elapsed',round(time.time()-t,1),flush=True)
  # A single representative for equivalent unordered branch pairs.
  seen=[];tried=0
  for x,y,A,a,B,c,ua,ub,score,rej in moves:
   if any((same(A,a,X,i) and same(B,c,Y,j)) or (same(A,a,Y,j) and same(B,c,X,i)) for X,i,Y,j in seen):continue
   seen.append((A,a,B,c));tried+=1
   if tried>width:break
   ca=sub(A,a,b-1)
   if ca is None:continue
   cb=sub(B,c,b-1)
   if cb is None:continue
   z=len(nodes);nodes.append({'P':P,'k':k,'b':b,'pair':[x,y],'children':[ca,cb]});known[key]=z;return z
  failed.add(key);return None
 P,k=normalize(P,k);root=sub(P,k,b)
 print('result',root,'stats',dict(C),'seconds',round(time.time()-t,1),flush=True)
 if root is not None:
  reachable=set()
  def walk(i):
   if i in reachable:return
   reachable.add(i)
   for j in nodes[i].get('children',[]):walk(j)
  walk(root);idx={i:j for j,i in enumerate(sorted(reachable))}
  keep=[]
  for i in sorted(reachable):
   row=nodes[i].copy()
   if 'children' in row:row['children']=[idx[j] for j in row['children']]
   keep.append(row)
  json.dump({'root':idx[root],'nodes':keep},open('projected-constructive-proof.json','w'),separators=(',',':'))
if __name__=='__main__':
 src=sys.argv[1] if len(sys.argv)>1 else 'median16-eight-pairs.txt'
 n,k,b,*P=map(int,open(src).read().split());assert len(P)==n
 run(tuple(P),k,b,int(sys.argv[2]) if len(sys.argv)>2 else 120,width=int(sys.argv[3]) if len(sys.argv)>3 else 4)
