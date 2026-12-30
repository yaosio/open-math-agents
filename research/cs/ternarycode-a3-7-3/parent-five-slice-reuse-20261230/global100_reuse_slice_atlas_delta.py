"""Reuse exact DRAT-verified slice-core orbit matches in all 21 real
five-coordinate projections. Every matched 4D core is lifted into its
constant coordinate slice, so it forbids the projected set independently
of parent choice. No abstract no-triples or color-label premise.
"""
import sys,json,itertools as I
from cnf_counter import CNF
m=json.load(open(sys.argv[1]));C=CNF(m['nv']);O={(tuple(T),tuple(y)):u for T,y,u in m['occ']};S=list(I.combinations(range(7),5));F=list(I.product(range(3),repeat=5));G=list(I.product(range(3),repeat=4));ix={w:i for i,w in enumerate(F)};ig={w:i for i,w in enumerate(G)}
N=[]
for l in open('/tmp/a373-parent-five-slice-normalized.txt'):
 q=list(map(int,l.split()));assert len(q)==q[0]+1;N.append(q[1:])
assert len(N)==117696
M=set()
for l in open('/tmp/a373-parent-five-slice-orbit-matches.txt'):
 p,t,x,j,y,k=map(int,l.split());assert F[x][:j]+F[x][j+1:]==G[y];A=[]
 for v in N[k]:
  q=tuple((a+b)%3 for a,b in zip(G[v],G[y]));A.append(ix[q[:j]+(F[x][j],)+q[j:]])
 assert x in A and len(set(A))==len(A);M.add(tuple(sorted(A)))
print('unique slice-core literal masks',len(M),flush=True)
for T in S:
 U=[O[T,y][0] for y in F]
 for A in sorted(M):C.add(*[-U[i] for i in A])
C.dump(sys.argv[2]);json.dump(dict(nv=C.n,nc=len(C.C)),open(sys.argv[2]+'.meta','w'));json.dump(sorted(M),open(sys.argv[2]+'.masks.json','w'))
print('all-projection slice-core clauses',len(C.C)-1,flush=True)
