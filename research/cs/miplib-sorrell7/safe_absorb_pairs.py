"""Absorb a clique of outsiders whose addition cannot raise a large block's alpha."""
import sys,json,time,functools
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from region_clique_lp import bad,ids,cliques

def cover_solver(W):
 C=cliques(W);rows=[];cols=[]
 for j,c in enumerate(C):
  for i in ids(c):rows.append(i);cols.append(j)
 A=csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(W),len(C)))
 def solve(P):
  rem=list(ids(P));M=A[rem,:]
  r=linprog(np.ones(len(C)),A_ub=-M,b_ub=-np.ones(len(rem)),bounds=(0,None),method='highs')
  if not r.success:return None
  scale=1000000;w=np.maximum(0,np.ceil(r.x*scale)).astype(np.int64)
  single=[]
  for i,v in enumerate(rem):
   c=int(w[M.indices[M.indptr[i]:M.indptr[i+1]]].sum())
   if c<scale:single.append((v,scale-c))
  # Exact weighted cover: clique supports restricted to P, explicit singleton repair.
  return [(C[j]&P,int(x))for j,x in enumerate(w)if x and C[j]&P]+[(1<<v,x)for v,x in single]
 return solve

def choose_clique(W):
 if not W:return []
 A=[sum(1<<j for j,w in enumerate(W)if i!=j and bad(v,w))for i,v in enumerate(W)]
 best=0
 def rec(P,S):
  nonlocal best
  if S.bit_count()+P.bit_count()<=best.bit_count():return
  if not P:
   if S.bit_count()>best.bit_count():best=S
   return
  while P:
   if S.bit_count()+P.bit_count()<=best.bit_count():return
   v=max(ids(P),key=lambda j:(P&A[j]).bit_count());P&=~(1<<v);rec(P&A[v],S|1<<v)
 rec((1<<len(W))-1,0);return [W[i]for i in ids(best)]
src,dst=sys.argv[1:3];d=json.load(open(src));B=d['old_blocks'];G=d.get('groups')or[{'words':b,'alpha':1}for b in d['clique_groups']]
V=set(w for b in B+G for w in b['words']);st=time.monotonic();proofs=[]
for step in range(24):
 R=set(range(2048))-V;best=[]
 for i,b in enumerate(B):
  W=b['words'];r=b['alpha'];full=(1<<len(W))-1;solve=cover_solver(W);cv=solve(full)
  if cv is None:continue
  v=sum(w for _,w in cv)
  candidates=[];safe={}
  for x in R:
   D=sum(1<<j for j,w in enumerate(W)if bad(x,w))
   left=full&~D
   inherited=[(M&left,w)for M,w in cv if M&left]
   u=sum(w for _,w in inherited)
   if u//1000000<r:safe[x]=inherited
   else:candidates.append((u,-D.bit_count(),x,left))
  # Reoptimization for candidates with best inherited bounds, limited work.
  for _,__,x,P in sorted(candidates)[:35]:
   q=solve(P)
   if q is not None and sum(w for _,w in q)//1000000<r:safe[x]=q
  first=choose_clique(sorted(safe));second=[];pairs={};allowed=[]
  # Two clique groups absorb at most two independent newcomers. For every
  # compatible cross pair require a rational certificate of loss >=2.
  for y in safe:
   if y in first:continue
   local={};ok=True
   for x in first:
    if bad(x,y):continue
    P=full&~sum(1<<j for j,w in enumerate(W)if bad(x,w)or bad(y,w))
    inherited=[(M&P,w)for M,w in cv if M&P]
    if sum(w for _,w in inherited)//1000000>=r-1:
     inherited=solve(P)
    if inherited is None or sum(w for _,w in inherited)//1000000>=r-1:ok=False;break
    local[(x,y)]=inherited
   if ok:allowed.append(y);pairs.update(local)
  second=choose_clique(allowed);clique=first+second
  pairs={f'{x},{y}':pairs[(x,y)]for x in first for y in second if not bad(x,y)}
  print('step',step,'block',i,'size',len(W),'safe',len(safe),'clique',len(clique),'sec',time.monotonic()-st,flush=True)
  if len(clique)>len(best):best=clique;bi=i;bc={x:safe[x]for x in clique};bp=pairs;bg=[first,second]
 if not best:break
 b=B[bi];W=b['words'];r=b['alpha'];assert all(bad(x,y)for group in bg for j,x in enumerate(group)for y in group[:j])
 for x in best:
  P=[j for j,w in enumerate(W)if not bad(x,w)]
  assert sum(w for _,w in bc[x])//1000000<r
  for j in P:assert sum(w for M,w in bc[x]if M>>j&1)>=1000000
  for M,w in bc[x]:assert all(bad(W[u],W[v])for u in ids(M)for v in ids(M)if u<v)
 for key,C in bp.items():
  x,y=map(int,key.split(','));P=[j for j,w in enumerate(W)if not bad(x,w)and not bad(y,w)]
  assert sum(w for _,w in C)//1000000<r-1
  for j in P:assert sum(w for M,w in C if M>>j&1)>=1000000
  for M,w in C:assert all(bad(W[u],W[v])for u in ids(M)for v in ids(M)if u<v)
 proofs.append({'block':bi,'prior_size':len(W),'alpha':r,'added':best,'clique_partition':bg,'certificates':{str(x):[(str(M),w)for M,w in bc[x]]for x in best},'pair_certificates':{k:[(str(M),w)for M,w in C]for k,C in bp.items()}})
 b['words']+=best;V.update(best)
 d['union_size']=len(V);Path(dst).write_text(json.dumps(d,indent=2));Path(dst+'.proof.json').write_text(json.dumps(proofs))
 print('EXACT expanded',len(V),'added',len(best),'seconds',time.monotonic()-st,flush=True)
