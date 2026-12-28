"""Trim an already checked RUP-only LRAT proof to the final empty clause dependency DAG.
No deletion or RAT is emitted; original CNF clause IDs are preserved.
"""
import sys
from pathlib import Path
p=Path(sys.argv[1]);q=Path(sys.argv[2]);needed=set();rows=[];empty=None;initial=0
# reading lines into memory bounded by input size; 42 MB for our largest inputs
for line in p.read_bytes().splitlines():
 a=line.split()
 if not a or a[1]==b'd':continue
 z=a.index(b'0');h=[int(x) for x in a[z+1:-1]];assert all(x>0 for x in h)
 id=int(a[0]);rows.append((id,line,h));
 if z==1:empty=id
assert empty is not None;needed.add(empty);out=[]
for id,line,h in reversed(rows):
 if id in needed:needed.remove(id);out.append(line);needed.update(h)
q.write_bytes(b'\n'.join(reversed(out))+b'\n');print(p.name,'learned',len(rows),'used',len(out),'base',len(needed),'bytes',p.stat().st_size,'->',q.stat().st_size)
