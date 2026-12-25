"""Search all odd target goals over the labeled base rules plus <=k extras.
No global conclusion; if no errors, skips or truncation, only this explicitly
restricted graph class is excluded. Any witness is written for normal checking.
"""
from pathlib import Path
import subprocess,time,sys
k=int(sys.argv[1]);width=int(sys.argv[2]);n=7;target=51;t=time.monotonic()
errors=trunc=attempts=done=0
for g in range(1,1<<n):
 if g.bit_count()%2==0:continue
 if Path('lease-stop.flag').exists():break
 p=subprocess.run(['./twofront_neighborhood',str(n),str(target),str(width),'1','2','paper-base.rules',str(g),str(k)],capture_output=True,text=True)
 Path(f'base-extra{k}-{g}.log').write_text(p.stdout+p.stderr);done+=1
 if p.returncode:errors+=1
 if 'FOUND' in p.stdout:print('FOUND',g,p.stdout[-500:],flush=True);break
 last=0;ct=0
 for l in p.stdout.splitlines():
  if l.startswith('depth'):
   q=l.split();ct+=int(q[5])>int(q[7]);last=int(q[q.index('attempted')+1])
 trunc+=ct;attempts+=last
 print('goal',g,'attempts',last,'trunc',ct,'rc',p.returncode,'wall',time.monotonic()-t,flush=True)
print('sweep',k,'goals',done,'errors',errors,'truncated layers',trunc,'attempts',attempts,'seconds',time.monotonic()-t,flush=True)
