"""Apply directly replayed forbidden partial supports conditional count>=10.
Universal cap10 already exact and live. No excluded lower-cardinality support
is assumed. Literal partial masks come from independent compression/replay.
"""
import itertools as I,json,re,sys
m=json.load(open(sys.argv[1]));O={(tuple(T),tuple(y)):u for T,y,u in m['occ']};keys=json.load(open(sys.argv[2]));T10={tuple(T):z for T,z,_ in keys}
P=list(I.product(range(3),repeat=3));pidx={p:i for i,p in enumerate(P)};perms=list(I.permutations(range(3)))
picks=[int(x) for x in re.findall(r'^PICK (\d+)',open(sys.argv[3]).read(),re.M)]
patterns=set()
for pick in picks:
 Z=[p for i,p in enumerate(P) if pick>>i&1]
 for q in perms:
  for f in I.product(perms,repeat=3):
   S=tuple(sorted(pidx[tuple(f[j][x[q[j]]] for j in range(3))] for x in Z));patterns.add(S)
assert len(patterns)==8640
with open(sys.argv[4],'w') as out:
 print('p cnf 819577',35*len(patterns),file=out)
 for T,z in T10.items():
  U=[O[T,y][5] for y in P]
  for p in sorted(patterns):
   print(-z,*[-U[i] for i in p],0,file=out)
print('conditional 10-high partial-support clauses',35*len(patterns))
