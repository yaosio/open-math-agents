"""Cumulative parent circuit repair pilot. UNSAT is algorithmic, crosscheck
with independently verified SAT results where available; caps unknown."""
import subprocess,json,sys,time,itertools
from pathlib import Path
F=list(itertools.product(range(3),repeat=7));A=json.load(open('/tmp/a373-aligned-new-near100.json'));R=[]
for r in range(int(sys.argv[1]),int(sys.argv[2])+1):
 for i,W in enumerate(A):
  if r==11 and i<5:continue # complete previous variant
  t=time.monotonic();p=subprocess.run(['/tmp/a373-parent-circuit-coregroup',str(r),sys.argv[3],'100'],input=' '.join(map(str,W))+'\n',text=True,capture_output=True)
  assert p.returncode==0,p.stderr
  s=p.stdout.strip();print(i,r,s,'wall',round(time.monotonic()-t,3),flush=True)
  if s.startswith('ANSWER'):
   Q=[F[int(x)] for x in s.split()[1:]]
   assert len(Q)==len(set(Q))==100 and all(sum(x!=y for x,y in zip(a,b))>=3 for a,b in itertools.combinations(Q,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in Q)+'\n');print('ANSWER independently verified');sys.exit(0)
  R.append(dict(i=i,r=r,result=s));Path('/tmp/a373-parent-circuit-coregroup-manifest.json').write_text(json.dumps(R))
