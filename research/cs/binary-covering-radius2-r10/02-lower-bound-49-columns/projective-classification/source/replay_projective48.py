from triangle_neighbors_bitparallel import *
from pathlib import Path
import json,time
start=time.monotonic()
for i,row in enumerate(json.loads(Path('agent-projective48-22-root-classes.json').read_text())):
 Q=[q<<2 for q in row['projection']]
 B,ne,E,dat=prep_projected(Q,[0,1,2,3])
 assert B is not None
 alive,n=bitparallel(B,E)
 stats=check(B,E,dat,setbits(alive))
 print(i,'orbit size',row['orbitSize'],'first-bit assignments',n,'survivors',alive.bit_count(),stats,flush=True)
 assert not any('solution' in k.lower() or 'unresolved' in k.lower() for k,v in stats.items() if v)
print('seconds',time.monotonic()-start)
