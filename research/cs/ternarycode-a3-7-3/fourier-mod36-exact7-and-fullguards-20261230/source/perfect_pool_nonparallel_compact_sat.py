"""Constructive restricted family: each 4D tail fiber is contained
in some ternary perfect nine-code; all 72 pool choices independently
available (nonparallel allowed). Not exhaustive over general codes."""
from itertools import product,combinations
from cnf_counter import CNF
from pathlib import Path
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4));I={v:i for i,v in enumerate(V)}
hd=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(V) if hd(x,y)>=3) for x in V]
def bits(m):
 while m:b=m&-m;m^=b;yield b.bit_length()-1
def en(m,k,s=0):
 if not k:yield s;return
 while m.bit_count()>=k:
  b=m&-m;m^=b;i=b.bit_length()-1;yield from en(m&A[i],k-1,s|b)
Q=set()
for s in en(A[0],8,1):
 for a in V:Q.add(sum(1<<I[tuple((i+j)%3 for i,j in zip(V[x],a))] for x in bits(s)))
Q=sorted(Q);assert len(Q)==72
D0=sum(1<<i for i in [0,13,26,32,42,46,61,65,75]);assert D0 in Q
C=CNF(0)
W=list(product(range(3),repeat=7));X={w:C.var() for w in W}
Z=[];u=[]
for p in P:
 z=[C.var() for _ in Q];Z.append(z);C.exact(z,1)
 x=[X[p+v] for v in V]
 for i,v in enumerate(x):
  allowed=[z[j] for j,q in enumerate(Q) if q>>i&1];assert len(allowed)==8
  C.add(-v,*allowed)
 u.append([C.count(x,k) for k in range(1,10)]);C.atmost(x,9)
C.add(X[(0,)*7]);C.add(Z[0][Q.index(D0)])
C.exact_groups(u,100)
for w in W:
 x=X[w]
 for v in range(7):
  for a in range(w[v]+1,3):C.add(-x,-X[w[:v]+(a,)+w[v+1:]])
 for i,j in combinations(range(7),2):
  for a in range(w[i]+1,3):
   for b in range(3):
    if b==w[j]:continue
    z=list(w);z[i]=a;z[j]=b;C.add(-x,-X[tuple(z)])
# Adjacent complete perfect-pool matchings and universal line cap13
# (for any three 9-code choices, every line graph is a union of cycles,
# hence alpha<=13; helper independently verified cap13 attained).
def N(p):return [i for i,q in enumerate(P) if hd(p,q)==1]
C.atmost([x[6] for x in u],3);C.atmost([x[5] for x in u],12)
for i,p in enumerate(P):
 for j in N(p):
  if i<j:
   for a in (7,8,9):C.add(-u[i][a-1],-u[j][9-a]);C.add(-u[j][a-1],-u[i][9-a])
 for k in (4,5,6):C.add(-u[i][k-1],-C.count([u[j][5] for j in N(p)],9-k))
 C.add(-u[i][5],-C.count([u[j][4] for j in N(p)],4))
for j in range(3):
 for p in product(range(3),repeat=2):
  line=[P.index(p[:j]+(a,)+p[j:]) for a in range(3)]
  C.atmost([v for i in line for v in u[i]],13)
# Other projection bounds follow from pairwise minimum distance;
# omit their large redundant counters in this compact constructive run.
f=Path('/tmp/a373-nonparallel-perfectpool-compact.cnf');C.dump(f)
Path('/tmp/a373-nonparallel-perfectpool-compact.words').write_text(''.join(f'{v} {"".join(map(str,w))}\n' for w,v in X.items()))
Path('/tmp/a373-nonparallel-perfectpool-compact.meta').write_text(''.join(f'{p} {j} {z} {q}\n' for p,row in enumerate(Z) for j,(z,q) in enumerate(zip(row,Q))))
print('perfect pools',len(Q),'vars',C.n,'clauses',len(C.C))
