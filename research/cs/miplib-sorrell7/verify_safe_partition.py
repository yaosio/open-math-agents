"""Independent scalar replay of stored clique-cover absorption certificates."""
import sys,json,gzip,itertools,time
from pathlib import Path
def conflict(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
def read_json(f):return json.loads(gzip.open(f,'rt').read())if f.endswith('.gz')else json.load(open(f))
src,proof,dst=sys.argv[1:4];z=read_json(src);steps=read_json(proof);expected=read_json(dst)
B=z['old_blocks'];G=z['clique_groups'];used=set()
for b in B:
 assert len(set(b['words']))==len(b['words'])and not used.intersection(b['words']);used.update(b['words'])
for g in G:
 assert len(set(g))==len(g)and not used.intersection(g);used.update(g)
 assert all(conflict(x,y)for x,y in itertools.combinations(g,2))
assert len(used)==z['union_size'] and sum(b['alpha']for b in B)+len(G)==198
scale=1000000;checks=0;st=time.monotonic()
def verify(W,r,X,C):
 global checks
 rem={i for i,w in enumerate(W)if all(not conflict(w,x)for x in X)}
 count=[0]*len(W);total=0
 for M,c in C:
  M=int(M);assert M>=0 and isinstance(c,int)and c>=0
  L=[i for i in range(M.bit_length())if M>>i&1]
  assert all(i in rem for i in L)
  assert all(conflict(W[i],W[j])for i,j in itertools.combinations(L,2))
  total+=c
  for i in L:count[i]+=c
 assert all(count[i]>=scale for i in rem)
 assert total//scale+len(X)<=r
 checks+=1
for step in steps:
 b=B[step['block']];W=b['words'];r=b['alpha'];X=step['added']
 assert len(W)==step['prior_size']and r==step['alpha']
 assert len(set(X))==len(X)and not used.intersection(X)
 cl=step.get('clique_partition',[X]);assert sorted(sum(cl,[]))==sorted(X)and len(cl)<=2
 for g in cl:assert all(conflict(x,y)for x,y in itertools.combinations(g,2))
 for x in X:verify(W,r,[x],step['certificates'][str(x)])
 if len(cl)==2:
  for x in cl[0]:
   for y in cl[1]:
    if not conflict(x,y):verify(W,r,[x,y],step['pair_certificates'][f'{x},{y}'])
 W.extend(X);used.update(X)
assert B==expected['old_blocks'] and G==expected['clique_groups'] and len(used)==expected['union_size']
base={int(x,2)for x in Path('baseline-198.txt').read_text().split()}
assert len(base)==198 and base<=used and all(not conflict(x,y)for x,y in itertools.combinations(base,2))
print('VERIFIED',len(steps),'steps',checks,'rational certificates','union',len(used),'seconds',time.monotonic()-st)
print('Conditional only on the separately checked initial two block capacities 62 and 70.')
