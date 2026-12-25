"""All canonical subgraphs whose reachability is contained in one guide's
global relation. Maximal legal supergraph B has the guide's same closure.
Count canonical row choices exactly; no claim that subgraphs all same R."""
import row_family_saturation as r
from math import prod
from pathlib import Path
import sys
for f in sys.argv[1:]:
 A=r.read(f);R=r.reach(A);out=[];counts=[]
 for e in range(14):
  m=sum(1<<u for u in range(128)if r.OLD[e]>>u&1 and R[u]>>(u^(1<<(e//2)))&1)
  P=[p for p in range(14)if p!=e and not(r.T[p]&r.OLD[e]&~m)]
  out.extend((p,e)for p in P);counts.append(sum(not(x&~m)for x in r.opt[e]))
 print(f,'allowed rules',len(out),'exact canonical subgraphs',prod(counts),'counts',counts)
 Path('saturated-'+f).write_text(''.join(f'{p} {e}\n'for p,e in out))
 assert r.reach(r.read('saturated-'+f))==R
