"""Exact full two-tag solver: OR of conjunctions of affine GF(2) equations.
This avoids enumerating free assignments on projections with large nullspaces."""
from triangle_quotient_lift import *
import time
def reduce_row(row,c,B):
 while row:
  i=row.bit_length()-1
  if i not in B:break
  a,b=B[i];row^=a;c^=b
 return row,c
def add_row(row,c,B):
 row,c=reduce_row(row,c,B)
 if not row:return c==0
 B[row.bit_length()-1]=(row,c)
 return True
def normalize(term,B):
 out=[]
 for a,b in term:
  a,b=reduce_row(a,b,B)
  if not a:
   if b:return None
  else:out.append((a,b))
 return tuple(sorted(out))
def solve_full(B,E,dat,cap=200000):
 n=N-3;B2={}
 for a,c in B.values():
  assert add_row(a,c&1,B2)
  assert add_row(a<<n,c>>1,B2)
 groups=[]
 for es in E.values():
  for v in range(4):
   groups.append([((row,(c^v)&1),(row<<n,((c^v)>>1)&1)) for row,c in es])
 groups.sort(key=len)
 nodes=0;stopped=False;cache=set()
 def dfs(B,groups):
  nonlocal nodes,stopped
  nodes+=1
  if nodes>cap:stopped=True;return None
  while True:
   best=None;nextgroups=[];forced=None
   for g in groups:
    terms=set();sat=False
    for term in g:
     z=normalize(term,B)
     if z is None:continue
     if not z:sat=True;break
     terms.add(z)
    if sat:continue
    if not terms:return None
    terms=tuple(sorted(terms));nextgroups.append(terms)
    if len(terms)==1:
     forced=terms[0];break
    if best is None or len(terms)<len(best):best=terms
   if forced is None:break
   if not all(add_row(a,c,B) for a,c in forced):return None
   # Recheck all still-unsatisfied groups after new equation.
  if best is None:return B
  key=tuple(sorted(B.items()))
  if key in cache:return None
  cache.add(key)
  for term in best:
   B1=B.copy()
   if not all(add_row(a,c,B1) for a,c in term):continue
   found=dfs(B1,nextgroups)
   if found is not None:return found
   if stopped:return None
  return None
 result=dfs(B2,groups)
 if result is not None:
  # arbitrary free zero assignment; solve pivots in increasing order
  z=0
  for j,(a,c) in sorted(result.items()):
   if ((a&z).bit_count()&1)!=c:z|=1<<j
  A0,Q,index,tag0,H=dat;L=[]
  for i,q in enumerate(Q):
   if i in tag0:t=tag0[i]
   else:t=((z>>index[i])&1)|(((z>>(index[i]+n))&1)<<1)
   L.append(q^H[t])
  assert len(set(L))==50 and len({a^b for a,b in combinations(L,2)})==1023
  return 'found',nodes,L
 return 'capped' if stopped else 'unsat',nodes,None
if __name__=='__main__':
 t=time.time();stats=Counter();nodes=0
 for H,tr,k in json.loads(Path('triangle-lift-eligible.json').read_text()):
  B,ne,E,dat=prepare(tuple(H),tuple(tr))
  if B is None:continue
  r,n,L=solve_full(B,E,dat,20000);stats[r]+=1;nodes+=n
  if r=='found':print('FOUND',L);break
  if r=='capped':print('capped',H,k,n,flush=True)
 print(stats,'nodes',nodes,'sec',time.time()-t)
