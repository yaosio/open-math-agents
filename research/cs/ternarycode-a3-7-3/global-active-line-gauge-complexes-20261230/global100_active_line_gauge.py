"""Set orientation parity for EVERY four-prefix fiber, unguarded.
This is an equisatisfiable auxiliary gauge, not a restriction on
actual words. The three line-color variables of each four-prefix cell
occur in no other cell's XOR. If fiber inactive (count<2), its colors
are unused by all intersection/degree/angular constraints, whose
guards require that line active (or fully occupied). Choose the three
unused colors to have odd parity; active ones already must. All
8505 line vars partition into 2835 disjoint triples. Thus all 11340
guarded XOR clauses can drop their occupancy guard. This improves
propagation through consecutive active fibers.
"""
import sys
from pathlib import Path
s=Path(sys.argv[1]).read_text().splitlines();h=s[0];n=int(h.split()[3]);assert n==317520
groups=set();f=[]
for i,line in enumerate(s[1:]):
 if i<11340:
  g,*v,z=map(int,line.split());assert g<0 and z==0 and len(v)==3
  groups.add(tuple(sorted(map(abs,v))));f.append(' '.join(map(str,v+[0])))
 else:f.append(line)
assert len(groups)==2835 and len({x for g in groups for x in g})==8505
assert sum(map(len,groups))==8505
Path(sys.argv[2]).write_text(h+'\n'+'\n'.join(f)+'\n')
print('removed 11340 auxiliary guards, partition',len(groups),'disjoint triples')
