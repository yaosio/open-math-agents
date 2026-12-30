"""Independent exact replay of every dual-loss exclusion. Verify each
rank row by complete threshold search, dual coverage with integers,
actual partial-code compatibility, weighted empty-row loss, and
single-deletion minimality for this PARTICULAR dual certificate.
Then add only verified actual-word negative clauses to scoped CNF.
"""
import itertools as I,json,sys
from pathlib import Path
R=json.load(open(sys.argv[1]));V=R['words'];N=len(V);W=list(I.product(range(3),repeat=7))
D=lambda i,j:sum(a!=b for a,b in zip(W[V[i]],W[V[j]]))
A=[sum(1<<j for j in range(N) if i!=j and D(i,j)>=3) for i in range(N)];U=(1<<N)-1;K=[U^(a|(1<<i)) for i,a in enumerate(A)]
def has(P,k):
 if k==0:return True
 while P.bit_count()>=k:
  b=P&-P;P-=b
  if has(P&A[b.bit_length()-1],k-1):return True
 return False
rows=[];weights=[0]*N;total=0
for q,b,d in zip(R['rows'],R['rhs'],R['dual']):
 assert d>=0 and len(q)==len(set(q))
 if not d:continue
 mask=sum(1<<i for i in q);assert not has(mask,b+1)
 for i in q:weights[i]+=d
 rows.append((mask,b*d));total+=b*d
assert min(weights)>=R['scale']
budget=total-100*R['scale']
def loss(S):
 P=0
 for i in S:P|=K[i]
 return sum(w for q,w in rows if not(q&~P))
C=[]
for l in Path(sys.argv[2]).read_text().splitlines():
 q,n,*S=map(int,l.split());assert len(S)==len(set(S))==n and all(D(i,j)>=3 for i,j in I.combinations(S,2))
 assert q==loss(S)>budget and all(loss([v for v in S if v!=i])<=budget for i in S)
 C.append(tuple(S))
assert len(C)==len(set(C))
print('VERIFIED',len(C),'masks','min',min(map(len,C)),'max',max(map(len,C)),'budget',budget,flush=True)
if len(sys.argv)>3:
 src=Path(sys.argv[3]);dest=Path(sys.argv[4]);p,cnf,n,m=src.open().readline().split();assert p=='p' and cnf=='cnf'
 with dest.open('w') as f:
  print('p cnf',n,int(m)+len(C),file=f)
  with src.open() as r:
   next(r)
   for line in r:f.write(line)
  for q in C:print(*[-i-1 for i in q],0,file=f)
 print('extended',n,int(m)+len(C))
