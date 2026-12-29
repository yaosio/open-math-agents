import json,subprocess,time,sys,itertools
from pathlib import Path
F=list(itertools.product(range(3),repeat=7));A=json.load(open('/tmp/a373-near100-witnesses.json'));rs=[]
for r in range(int(sys.argv[1]),int(sys.argv[2])+1):
 for i,W in enumerate(A):
  t=time.monotonic();p=subprocess.run(['/tmp/a373-defect-clique-fast',str(r),sys.argv[3]],input=' '.join(map(str,W))+'\n',text=True,capture_output=True)
  z=p.stdout.strip();print(i,r,z,'total',round(time.monotonic()-t,3),flush=True)
  if 'WORDS' in z:
   line=z.splitlines()[0];Q=[F[int(x)] for x in line.split('WORDS ')[1].split()]
   assert len(Q)==len(set(Q))==100 and all(sum(x!=y for x,y in zip(a,b))>=3 for a,b in itertools.combinations(Q,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in Q)+'\n');print('ANSWER independently verified',flush=True);sys.exit(0)
  rs.append(dict(i=i,r=r,result=z,elapsed=time.monotonic()-t));json.dump(rs,open('/tmp/a373-defect-clique-fast-manifest.json','w'),indent=2)
