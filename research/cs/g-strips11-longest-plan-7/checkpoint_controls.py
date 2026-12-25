"""Compare direct and deliberately interrupted deletion searches."""
import random,subprocess
from pathlib import Path
rng=random.Random(154);count=split=0
for i in range(30):
 n=3;U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
 A=rng.sample(U,12);f=Path('resume-small.rules');f.write_text(''.join(f'{p} {e}\n'for p,e in A))
 L=5;g=rng.choice([1,2,4,7]);args=[str(n),str(L),str(f),str(g)];ck=Path('resume-small.ckpt');ck.unlink(missing_ok=True)
 d=subprocess.run(['./edge_delete_waypoint',*args,'1000000','0'],capture_output=True,text=True,check=True)
 for j in range(1000):
  p=subprocess.run(['./edge_delete_checkpoint',*args,'3','0',str(ck)],capture_output=True,text=True,check=True)
  if 'FOUND' in p.stdout or 'EXHAUSTED' in p.stdout:break
 else:raise AssertionError('unfinished')
 assert ('FOUND' in d.stdout)==('FOUND' in p.stdout)
 count+=1;split+=j>0
print('Checkpoint controls',count,'successful;',split,'actually split into multiple batches')
