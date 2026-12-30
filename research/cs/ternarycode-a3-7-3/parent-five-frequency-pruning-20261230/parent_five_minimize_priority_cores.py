"""Verify/minimize selected small unconditional cores from parent extension pilot.
No unchecked core used. Final DRAT-trim verifies every retained exclusion.
"""
import sys,subprocess,json,os,time
from fixed_projected_coloring import build,F
from pathlib import Path
cad,trim,inp,out=sys.argv[1:5]
cap=int(sys.argv[5]);cores=[]
for l in open(inp):
 q=list(map(int,l.split()));assert q[0]==len(q)-1
 if q[0]<=cap:cores.append(q[1:])
seen=set();ans=[]
root=Path('/tmp/a373-parent-five-priority-core-min');root.mkdir(exist_ok=True)
path=root/'temp.cnf';proof=root/'temp.drat';log=root/'temp.log'
def test(P,cert=False):
 C,_=build([F[i] for i in P]);C.dump(path)
 cmd=[cad,'-q','-t','2',str(path)]
 if cert:cmd.append(str(proof))
 with open(log,'w') as f:r=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT).returncode
 if cert and r==20:
  z=subprocess.run([trim,str(path),str(proof)],capture_output=True,text=True,timeout=30)
  assert 's VERIFIED' in z.stdout,z.stdout[-1000:]
 return r
for P in sorted(cores,key=lambda p:(len(p),p)):
 if any(set(q)<=set(P) for q in ans):continue
 if test(P)!=20:continue
 old=len(P);i=0
 while i<len(P):
  Q=P[:i]+P[i+1:]
  if test(Q)==20:P=Q
  else:i+=1
 key=tuple(P)
 if key in seen:continue
 assert test(P,True)==20
 seen.add(key);ans.append(P)
 # retain exact proof bytes for new small patterns
 for src,ext in [(path,'.cnf'),(proof,'.drat')]:
  (root/(f'core{len(ans)-1}'+ext)).write_bytes(src.read_bytes())
 print('verified core',len(ans)-1,'old',old,'new',len(P),P,flush=True)
json.dump(ans,open(out,'w'));print('total',len(ans),'sizes',[len(p) for p in ans],flush=True)
