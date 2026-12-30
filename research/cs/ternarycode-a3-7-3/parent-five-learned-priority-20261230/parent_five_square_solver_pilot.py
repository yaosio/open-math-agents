import sys,json,subprocess,time
from pathlib import Path
from fixed_projected_square_coloring import build,F
cad,trim,prior=sys.argv[1:4];q=json.load(open(prior));A=[z for z in q if z['status']==0];R=Path('/tmp/a373-parent-five-square-proof');R.mkdir(exist_ok=True);ans=[];t=time.monotonic()
for k,z in enumerate(A):
 C,Y=build([F[x] for x in z['P']]);p=R/'temp.cnf';d=R/'temp.drat';C.dump(p)
 r=subprocess.run([cad,'-q','-c','3000',str(p),str(d)],stdout=subprocess.DEVNULL).returncode;v=False
 if r==20:
  a=subprocess.run([trim,str(p),str(d)],capture_output=True,text=True,timeout=60);assert 's VERIFIED' in a.stdout;v=True
  (R/f'class{z["id"]}.cnf').write_bytes(p.read_bytes());(R/f'class{z["id"]}.drat').write_bytes(d.read_bytes())
 ans.append(dict(id=z['id'],P=z['P'],frequency=z['frequency'],status=r,verified=v))
 if (k+1)%10==0:print('tests',k+1,'sat',sum(z['status']==10 for z in ans),'unsat',sum(z['verified'] for z in ans),'unknown',sum(z['status']==0 for z in ans),'sec',round(time.monotonic()-t,2),flush=True)
json.dump(ans,open('/tmp/a373-parent-five-square-pilot-results.json','w'))
print('END tests',len(ans),'sat',sum(z['status']==10 for z in ans),'unsat',sum(z['verified'] for z in ans),'unknown',sum(z['status']==0 for z in ans),'sec',round(time.monotonic()-t,2),flush=True)
