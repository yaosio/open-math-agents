"""Exact constructive residual branch chosen by LP frontier. Fixing
compatible B is a scoped branch, all ambient words compatible with B
are available. Conflict-clique grouping is equivalent cardinality.
Transfer independently certified global mask images that remain possible
in B∪P, dropping fixed literals; also global near-seed overlap caps.
"""
import itertools as I,json,sys,random
from pathlib import Path
import numpy as np
from cnf_counter import CNF
sys.setrecursionlimit(10000)
F=json.load(open(sys.argv[1]));r=F[int(sys.argv[2])];B=set(r['fixed']);V=r['pool'];N=len(V);X={w:i+1 for i,w in enumerate(V)};W=list(I.product(range(3),repeat=7))
def d(a,b):return sum(u!=v for u,v in zip(W[a],W[b]))
assert all(d(a,b)>=3 for a,b in I.combinations(B,2))
assert V==[w for w in range(2187) if w not in B and all(d(w,b)>=3 for b in B)]
A=[0]*N;edges=[]
for i,j in I.combinations(range(N),2):
 if d(V[i],V[j])<3:A[i]|=1<<j;A[j]|=1<<i;edges.append((i,j))
def bits(q):
 while q:
  p=q&-q;q-=p;yield p.bit_length()-1
def groups(seed):
 rng=random.Random(seed);P=(1<<N)-1;G=[]
 while P:
  Q=P;g=[]
  while Q:
   v=max(bits(Q),key=lambda v:((A[v]&Q).bit_count(),rng.random()));g.append(v);P^=1<<v;Q&=A[v]
  G.append(g)
 return G
G=min((groups(s) for s in range(32)),key=len)
assert sorted(v for q in G for v in q)==list(range(N)) and all(A[i]>>j&1 for q in G for i,j in I.combinations(q,2))
C=CNF(N)
for i,j in edges:C.add(-i-1,-j-1)
Y=[]
for q in G:
 if len(q)==1:Y.append(q[0]+1);continue
 y=C.var();Y.append(y);C.add(-y,*[i+1 for i in q])
 for i in q:C.add(-i-1,y)
need=100-len(B);C.atmost([-y for y in Y],len(Y)-need)
base=(C.n,len(C.C));masks=set();Q=np.zeros(2187,np.int8);Q[list(B)+V]=1
R=json.load(open(sys.argv[3]));U=np.array(W,np.int16);p=3**np.arange(6,-1,-1)
for r0 in R:
 S=r0['words']
 for k in range(7):
  S0=U[S][:,[(i+k)%7 for i in range(7)]];T=(((U[:,None,:]+S0[None,:,:])%3)@p).astype(np.int16)
  score=Q[T].sum(axis=1)
  for t in np.flatnonzero(score==len(S)):
   a=tuple(sorted(X[int(x)] for x in T[t] if int(x) not in B));masks.add(a)
for q in sorted(masks):C.add(*[-x for x in q])
# Prior globally valid seed overlaps, actual word semantics.
overlap=0
for l in Path(sys.argv[4]).read_text().splitlines()[1:]:
 c,n,*S=map(int,l.split());assert n==len(S);S=set(S)
 if n!=100:continue
 k=c-len(S&B);q=[X[w] for w in V if w in S]
 if k>=min(need,len(q)):continue
 if k<0:C.add();overlap+=1;continue
 C.atmost(q,k);overlap+=1
out=Path(sys.argv[5]);C.dump(out);out.with_suffix('.map.json').write_text(json.dumps(dict(fixed=sorted(B),pool=V,need=need,groups=G,branch=int(sys.argv[2]),masks=[list(q) for q in masks])))
# Prepare exact optional near-parent phases for all actual and group vars.
S=set(map(int,Path(sys.argv[6]).read_text().split()))
phase=[i+1 if w in S else -i-1 for i,w in enumerate(V)]
for q,y in zip(G,Y):
 if len(q)>1:phase.append(y if any(V[i] in S for i in q) else -y)
out.with_suffix('.phase').write_text(' '.join(map(str,phase)))
print('branch',sys.argv[2],'fixed',len(B),'pool',N,'need',need,'groups',len(Y),'base',base,'global clauses',len(masks),'min length',min(map(len,masks),default=0),'overlap',overlap,'total',C.n,len(C.C),flush=True)
