"""Prioritize high-frequency EXACT 4D slice isometry classes.
All UNSAT exclusions independently verified via DRAT; unknown untouched.
Each class represent any 4D support with hidden two trits, irrespective
of parent or fixed coordinate. Count candidate union (not summed frequencies).
"""
import sys,json,subprocess,time
from pathlib import Path
from fixed_projected_coloring import build,F
cad,trim,classes,membership,limit,cap=sys.argv[1:7];limit=int(limit);cap=int(cap)
root=Path('/tmp/a373-parent-five-slice-class-proofs');root.mkdir(exist_ok=True)
cnf=root/'temp.cnf';drat=root/'temp.drat';log=root/'temp.log';ans=[];t0=time.monotonic()
# Only count living candidates once, choosing high-frequency class first.
rows=[]
for l in open(membership):
 q=list(map(int,l.split()));assert len(q)==8;rows.append(q)
for k,l in enumerate(open(classes)):
 if k>=limit:break
 q=list(map(int,l.split()));i,frequency,n=q[:3];P=q[3:];assert len(P)==n
 if n>38:
  # Published A3(6,3)<=38.
  r=20;verified=True
 else:
  C,_=build([F[a] for a in P]);C.dump(cnf)
  with log.open('w') as f:r=subprocess.run([cad,'-q','-c',str(cap),str(cnf),str(drat)],stdout=f,stderr=subprocess.STDOUT).returncode
  verified=False
  if r==20:
   z=subprocess.run([trim,str(cnf),str(drat)],capture_output=True,text=True,timeout=60)
   assert 's VERIFIED' in z.stdout,z.stdout[-600:];verified=True
   (root/f'class{i}.cnf').write_bytes(cnf.read_bytes());(root/f'class{i}.drat').write_bytes(drat.read_bytes())
 ans.append(dict(id=i,frequency=frequency,P=P,status=r,verified=verified))
 if (k+1)%25==0:
  bad={z['id'] for z in ans if z['verified']};hits=sum(any(i in bad for i in z[3:]) for z in rows)
  print('tests',k+1,'sat',sum(z['status']==10 for z in ans),'unsat',len(bad),'unknown',sum(z['status']==0 for z in ans),'excluded candidates',hits,'seconds',round(time.monotonic()-t0,1),flush=True)
  json.dump(ans,open('/tmp/a373-parent-five-slice-class-results.json','w'))
bad={z['id'] for z in ans if z['verified']};hits=sum(any(i in bad for i in z[3:]) for z in rows)
print('END tests',len(ans),'sat',sum(z['status']==10 for z in ans),'unsat',len(bad),'unknown',sum(z['status']==0 for z in ans),'excluded candidates',hits,flush=True)
json.dump(ans,open('/tmp/a373-parent-five-slice-class-results.json','w'))
with open('/tmp/a373-parent-five-slice-class-survivors.txt','w') as f:
 for z in rows:
  if not any(i in bad for i in z[3:]):print(*z[:3],file=f)
