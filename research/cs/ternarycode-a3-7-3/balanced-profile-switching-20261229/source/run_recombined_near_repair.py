"""Cumulative minimal repair search for the 32 distinct signature pilots.
Radii <=7 completed by prior original solver. A cap remains unknown;
do not assert larger-radius exclusions when smaller radii are unknown."""
import json,subprocess,time,sys,itertools
from pathlib import Path
F=list(itertools.product(range(3),repeat=7));P=json.load(open('/tmp/a373-recombined-near-pilots.json'));R=[];unknown=set();assert int(sys.argv[1])==1
for r in range(int(sys.argv[1]),int(sys.argv[2])+1):
 for i,x in enumerate(P):
  if i in unknown:continue
  t=time.monotonic();exe='/tmp/a373-defect-clique-partner' if r<=8 else '/tmp/a373-defect-clique-cavity-flat';res=subprocess.run([exe,str(r),sys.argv[3]],input=' '.join(map(str,x['words']))+'\n',text=True,capture_output=True);z=res.stdout.strip()
  print(i,r,z,'wall',round(time.monotonic()-t,3),flush=True)
  if 'WORDS' in z:
   line=z.splitlines()[0];Q=[F[int(x)] for x in line.split('WORDS ')[1].split()]
   assert len(Q)==len(set(Q))==100 and all(sum(x!=y for x,y in zip(a,b))>=3 for a,b in itertools.combinations(Q,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in Q)+'\n');print('ANSWER independently verified',flush=True);sys.exit(0)
  if 'UNSAT' not in z:unknown.add(i)
  R.append(dict(i=i,r=r,result=z));json.dump(R,open('/tmp/a373-recombined-near-repair-manifest.json','w'),indent=2)
 print('radius',r,'unresolved',len(unknown),flush=True)
