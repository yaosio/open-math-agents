from pathlib import Path
from sys import argv
for O in map(int,argv[1:]):
 out=set()
 for l in Path(f'/tmp/a21-t21-occ-{O}.txt').read_text().splitlines():
  _,T,W=map(int,l.split()[:3]);v=[int(x.split(':')[0])for x in l.split()[3:]]
  ma=sorted(c for c in v if c%2);mi=sorted(c for c in v if not c%2);mi=[0]*(21-O-len(mi))+mi
  out.add((T,W,*ma,*mi))
 Path(f'/tmp/a21-t21-occupancy-profiles-{O}.txt').write_text('\n'.join(' '.join(map(str,v))for v in sorted(out))+'\n')
