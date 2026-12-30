"""Incremental exploratory assumption split; each UNSAT reported
as provisional until independent proof on explicit unit branch."""
import subprocess,json,time,itertools
from pathlib import Path
base=Path('/tmp/a373-h3-u12-heavycases56-s3-singleton-rup.cnf')
branches=json.loads(Path('/tmp/a373-h3-u12-heavycases56-singleton-branches.json').read_text())
words={int(i):w for i,w in map(str.split,Path('/tmp/a373-h3-u12-heavycases56-s3-singleton.words').read_text().splitlines())}
slots=Path('/tmp/a373-h3-m56-singleton-slots');slots.write_text(' '.join(map(str,words))+'\n')
dummy=Path('/tmp/a373-h3-m56-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n')
p=subprocess.Popen(['/tmp/a373-incremental-phase',str(base),str(dummy),str(slots)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
assert p.stdout.readline().strip()=='READY'
remaining=list(range(len(branches)))
try:
 for sec in (60,120,240):
  for i in remaining[:]:
   z,u,loc=branches[i];t=time.monotonic()
   p.stdin.write(f'MA {sec} 2 {z} {u}\n');p.stdin.flush()
   L=list(map(int,p.stdout.readline().split()));assert L
   rc=L[0];print('branch',i,z,u,loc,'limit',sec,'rc',rc,'secs',time.monotonic()-t,'failed',L[1:] if rc==20 else [],flush=True)
   if rc==10:
    W=[words[x] for x in L[1:] if x in words]
    assert len(set(W))==len(W)==100 and min(sum(a!=b for a,b in zip(x,y)) for x,y in itertools.combinations(W,2))>=3
    Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(W)+'\n');print('ANSWER independently verified',flush=True);raise SystemExit
   if rc==20:
    remaining.remove(i)
    # Verify separately later. This file is explicit assumptions.
    Path(f'/tmp/a373-m56-branch{i}-provisional-unsat.txt').write_text(f'{z} {u}\n')
  if not remaining:break
finally:
 p.stdin.write('Q\n');p.stdin.flush();p.wait()
print('remaining',remaining)
