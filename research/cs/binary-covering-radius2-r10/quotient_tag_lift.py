"""Exact parity lifting test for projection of a given 50-point near-basis."""
import sys,json,itertools,collections
from pathlib import Path
def project(A,g):
 p=1<<(g.bit_length()-1)
 return [x^(g if x&p else 0) for x in A]
def system(A,g):
 q=project(A,g);p=1<<(g.bit_length()-1)
 pairs=collections.defaultdict(list)
 for i,j in itertools.combinations(range(len(A)),2):
  pairs[q[i]^q[j]].append((1<<i)|(1<<j))
 if 0 not in pairs or any(len(pairs[d])<2 for d in range(1,1024) if not (d&p)):return None
 eq=[(e,1) for e in pairs[0]]
 # Affine gauge: add any affine function of projected coordinates to the tags.
 # Choose an independent set of augmented (q,1) points; prescribe zero on them.
 gauge={}
 for i,x in enumerate(q):
  v=x|1024
  while v:
   k=v.bit_length()-1
   if k not in gauge:
    gauge[k]=v;eq.append((1<<i,0));break
   v^=gauge[k]
 assert len(gauge)==10
 clauses=[]
 for d,es in pairs.items():
  if not d:continue
  if len(es)==2:eq.append((es[0]^es[1],1))
  else:clauses.append([es[0]^e for e in es[1:]])
 return eq,clauses
def eliminate(eq,n):
 basis={}
 for row,b in eq:
  while row:
   x=row.bit_length()-1
   if x not in basis:basis[x]=(row,b);break
   v,c=basis[x];row^=v;b^=c
  else:
   if b:return None
 return basis
def test(A):
 n=len(A); counts=collections.Counter();cases=[]
 r=[0]*1024
 for x,y in itertools.combinations(A,2):r[x^y]+=1
 H=[x for x in range(1,1024) if r[x]==0]
 eligible=[g for g in range(1,1024) if r[g] and all(r[h^g]>=2 for h in H if h!=g)]
 counts['capacity failure']=1023-len(eligible)
 for g in eligible:
  s=system(A,g)
  if s is None:counts['capacity failure']+=1;continue
  eq,clauses=s
  b=eliminate(eq,n)
  if b is None:counts['linear contradiction']+=1;continue
  # Gauge: adding linear character of projection and constant leaves every constraint invariant.
  free=[i for i in range(n) if i not in b]
  counts['consistent']+=1
  cases.append((g,len(free),len(eq),len(clauses)))
  if len(free)>22: print('uncapped algebraic branch needed',g,len(free));continue
  for u in range(1<<len(free)):
   z=sum(1<<i for j,i in enumerate(free) if u>>j&1)
   for j,(row,c) in sorted(b.items()):
    if ((row&z).bit_count()&1)!=c:z|=1<<j
   if all(any((x&z).bit_count()&1 for x in C) for C in clauses):
    Q=project(A,g);B=[x^(g if z>>i&1 else 0) for i,x in enumerate(Q)]
    assert len(set(B))==n and len({x^y for x,y in itertools.combinations(B,2)})==1023
    print('SOLUTION',B);return counts,cases
 return counts,cases
if __name__=='__main__':
 A=[0]+json.loads(Path(sys.argv[1]).read_text())
 print(len(A),test(A))
