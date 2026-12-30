"""Exact R=2 normalized model with both special tensor orbit anchors.
Retains all original word IDs and only changes allowed isometric representatives.
"""
import runpy,json
from pathlib import Path
from itertools import product
from cnf_counter import CNF
ns=runpy.run_path('astra_r2_normalized_sat.py');C=ns['C'];occ=ns['occ'];X=ns['X'];W3=list(product(range(3),repeat=3));T=json.loads(Path('/tmp/a373-astra-r2-special-types.json').read_text());assert len(T)==35
z=[ [C.var() for _ in T] for __ in range(2)]
for j,coords in enumerate(((0,1,2),(3,4,5))):
 C.exact(z[j],1)
 for k,t in enumerate(T):
  for i,y in enumerate(W3):
   if i==0:continue
   u=occ[coords,y][3];C.add(-z[j][k],-u if t['mask']>>i&1 else u)
for i in range(35):
 for j in range(i):C.add(-z[0][i],-z[1][j])
# A high section pair intersection at most one edge of size11 -> each
# special triple union mass71 or72; dual certificate gives outside<=22,
# strengthened to21 when either special has an 11 edge.
outside=[v for w,v in X.items() if all(w[i]!=0 for i in range(6))];a=C.count(outside,22);C.atmost(outside,22)
for j in range(2):
 for i,t in enumerate(T):
  if t['h']:C.add(-z[j][i],-a)
# One exact minimum-pair conditional branch can be exposed via literal total
# pair excess counts, but not asserted here without global necessity.
path=Path('/tmp/a373-astra-r2-normalized-anchored.cnf');C.dump(path);Path(str(path)+'.meta').write_text(json.dumps({'types':z,'original_words':2187,'outside22':a}));print('anchored R2',C.n,len(C.C),'types',len(T),flush=True)
