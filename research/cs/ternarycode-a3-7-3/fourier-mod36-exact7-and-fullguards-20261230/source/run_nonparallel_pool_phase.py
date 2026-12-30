from pathlib import Path
from subprocess import Popen,PIPE
from itertools import combinations
import time
b='/tmp/a373-nonparallel-perfectpool-compact';w={int(x):s for x,s in map(str.split,Path(b+'.words').read_text().splitlines())}
Path(b+'.slots').write_text(' '.join(map(str,w)));Path(b+'.dummy').write_text('p cnf 1 0\n')
p=Popen(['/tmp/a373-incremental-phase',b+'.dummy',b+'.cnf',b+'.slots'],stdin=PIPE,stdout=PIPE,text=True,bufsize=1)
assert p.stdout.readline().strip()=='READY'
h=Path(b+'-phase.txt').read_text().split();p.stdin.write('P S '+str(len(h))+' '+' '.join(h)+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
t=time.monotonic();p.stdin.write('S 300 0\n');p.stdin.flush();l=p.stdout.readline().split();print('rc',l[0],'secs',time.monotonic()-t,flush=True)
if l[0]=='10':
 W=sorted(w[int(x)] for x in l[1:] if int(x) in w);assert len(W)==100 and len(set(W))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(W,2));Path('/tmp/a373-nonparallel-perfectpool-ANSWER.txt').write_text('\n'.join(W)+'\n')
p.stdin.write('Q\n');p.stdin.flush();p.wait()
