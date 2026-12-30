"""Same actual 476-word union as direct SAT, with disjoint conflict-clique
partition encoding. Every clique contributes at most one selected word,
so count occupancy gates instead of individual words. Generate diverse
greedy partitions, choose the fewest groups under exact checks.
"""
import itertools as I,json,sys,random
from pathlib import Path
from cnf_counter import CNF
sys.setrecursionlimit(10000)
W=list(I.product(range(3),repeat=7));V=json.load(open(sys.argv[1]));N=len(V);A=[0]*N;edges=[]
for i,j in I.combinations(range(N),2):
 if sum(a!=b for a,b in zip(W[V[i]],W[V[j]]))<3:A[i]|=1<<j;A[j]|=1<<i;edges.append((i,j))
def bits(q):
 while q:
  p=q&-q;q-=p;yield p.bit_length()-1
def groups(seed):
 rng=random.Random(seed);P=(1<<N)-1;G=[]
 while P:
  Q=P;g=[]
  while Q:
   # Degree in remaining clique candidate set, randomized tie break only.
   v=max(bits(Q),key=lambda v:((A[v]&Q).bit_count(),rng.random()));g.append(v);P^=1<<v;Q&=A[v]
  G.append(g)
 return G
G=min((groups(s) for s in range(48)),key=lambda g:len(g))
assert sorted(v for q in G for v in q)==list(range(N))
assert all(A[i]>>j&1 for q in G for i,j in I.combinations(q,2))
C=CNF(N)
for i,j in edges:C.add(-i-1,-j-1)
Y=[]
for q in G:
 if len(q)==1:Y.append(q[0]+1);continue
 y=C.var();Y.append(y);C.add(-y,*[i+1 for i in q])
 for i in q:C.add(-i-1,y)
C.add(C.count(Y,100));p=Path(sys.argv[2]);C.dump(p);p.with_suffix('.groups.json').write_text(json.dumps(G))
print('pool',N,'groups',len(G),'sizes',sorted([len(q) for q in G],reverse=True),'vars',C.n,'clauses',len(C.C),flush=True)
