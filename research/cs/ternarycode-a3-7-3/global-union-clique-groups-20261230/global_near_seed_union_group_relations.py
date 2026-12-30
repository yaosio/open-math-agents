"""Verified conflict-clique partition and occupancy-level local relations.
Each exact group has a gate. Pair/triple gate clauses are added only when
NO compatible representative set exists. Short conditional clauses
forbid selecting actual word(s) with an entirely blocked target group.
No symmetry or extra restriction beyond the fixed candidate union.
"""
import itertools as I,json,sys
from pathlib import Path
from cnf_counter import CNF
sys.setrecursionlimit(10000)
W=list(I.product(range(3),repeat=7));V=json.load(open(sys.argv[1]));G=json.load(open(sys.argv[2]));N=len(V);A=[0]*N;edges=[]
for i,j in I.combinations(range(N),2):
 if sum(a!=b for a,b in zip(W[V[i]],W[V[j]]))<3:A[i]|=1<<j;A[j]|=1<<i;edges.append((i,j))
assert sorted(v for g in G for v in g)==list(range(N))
assert all(A[i]>>j&1 for g in G for i,j in I.combinations(g,2))
U=(1<<N)-1;B=[U^(q|(1<<i)) for i,q in enumerate(A)];M=[sum(1<<i for i in g) for g in G]
C=CNF(N)
for i,j in edges:C.add(-i-1,-j-1)
Y=[]
for q in G:
 if len(q)==1:Y.append(q[0]+1);continue
 y=C.var();Y.append(y);C.add(-y,*[i+1 for i in q])
 for i in q:C.add(-i-1,y)
# Count at most |G|-100 empty groups.
C.atmost([-y for y in Y],len(G)-100)
base=len(C.C);two=three=word=pair=0
blocked=set()
for i,j in I.combinations(range(len(G)),2):
 if not any(B[w]&M[j] for w in G[i]):
  C.add(-Y[i],-Y[j]);blocked.add((i,j));two+=1
for i,j,k in I.combinations(range(len(G)),3):
 if (i,j) in blocked or (i,k) in blocked or (j,k) in blocked:continue
 if not any(B[w]&B[v]&M[k] for w in G[i] for v in G[j] if B[w]>>v&1):
  C.add(-Y[i],-Y[j],-Y[k]);three+=1
# A chosen word forces a group empty if it conflicts with EVERY member.
owner={v:i for i,g in enumerate(G) for v in g}
for w in range(N):
 for k in range(len(G)):
  if k!=owner[w] and not(B[w]&M[k]):
   C.add(-w-1,-Y[k]);word+=1
# Pair of compatible actual words jointly blocks a group neither blocks alone.
for k,g in enumerate(G):
 Q=[w for w in range(N) if owner[w]!=k and 0<(B[w]&M[k]).bit_count()<len(g)]
 for w,v in I.combinations(Q,2):
  if B[w]>>v&1 and not(B[w]&B[v]&M[k]):
   C.add(-w-1,-v-1,-Y[k]);pair+=1
p=Path(sys.argv[3]);C.dump(p);print('partition',len(G),'vars',C.n,'base clauses',base,'pair gate',two,'triple gate',three,'single word gate',word,'two word gate',pair,'total',len(C.C),flush=True)
