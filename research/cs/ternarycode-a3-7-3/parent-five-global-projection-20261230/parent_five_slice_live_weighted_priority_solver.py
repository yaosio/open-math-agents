"""Greedy exact pruning by live candidate coverage of canonical slice classes.
On verified UNSAT, remove every affected projected100 candidate and
decrement the marginal gain of its other classes. SAT or UNKNOWN never cut.
Prioritizes most useful new tests; retries UNKNOWN with higher cap only
when adjusted remaining gain justifies extra work.
"""
import sys,json,subprocess,time,heapq,gzip,hashlib
from pathlib import Path
from collections import defaultdict
from fixed_projected_coloring import build,F
cad,trim,classes,membership,limit,prior=sys.argv[1:7];limit=int(limit);weights=json.load(open(sys.argv[7]))
R=Path('/tmp/a373-parent-five-slice-class-proofs');R.mkdir(exist_ok=True)
cnf=R/'temp.cnf';drat=R/'temp.drat';log=R/'temp.log'
P={};freq={}
for l in open(classes):
 i,f,n,*q=map(int,l.split());assert len(q)==n;P[i]=q;freq[i]=f
rows=[];inc=defaultdict(list)
for l in open(membership):
 p,t,x,*A=map(int,l.split());r=len(rows);A=tuple(sorted(set(A)));rows.append((p,t,x,A))
 for i in A:inc[i].append(r)
ans=json.load(open(prior));alive=bytearray([1])*len(rows);gain={i:len(inc[i]) for i in P}
state={};attempt={}
for z in ans:
 i=z['id'];state[i]=z['status'];attempt[i]=attempt.get(i,0)+1
def remove(i):
 removed=0
 for r in inc[i]:
  if not alive[r]:continue
  alive[r]=0;removed+=1
  for j in rows[r][3]:gain[j]-=1
 return removed
for z in ans:
 if z['verified']:assert z['status']==20;remove(z['id'])
H=[]
def priority(i):
 if state.get(i) in (10,20) or attempt.get(i,0)>=2 or not gain[i]:return -1
 q=gain[i]*weights[i]/(5 if attempt.get(i,0) else 1)
 return q if q>=3 else -1
for i in P:
 q=priority(i)
 if q>=0:heapq.heappush(H,(-q,i,gain[i],attempt.get(i,0)))
print('starting candidates',sum(alive),'known tests',len(ans),flush=True)
start=time.monotonic();tests=0;newunsat=0
while tests<limit and H:
 neg,i,g,a=heapq.heappop(H);q=priority(i)
 if q<0:continue
 if g!=gain[i] or a!=attempt.get(i,0):
  heapq.heappush(H,(-q,i,gain[i],attempt.get(i,0)));continue
 assert abs(-neg-q)<1e-12
 P_i=P[i];C,_=build([F[v] for v in P_i]);C.dump(cnf)
 cap=15000 if a else 3000
 with log.open('w') as f:r=subprocess.run([cad,'-q','-c',str(cap),str(cnf),str(drat)],stdout=f,stderr=subprocess.STDOUT).returncode
 verified=False;removed=0
 if r==20:
  z=subprocess.run([trim,str(cnf),str(drat)],capture_output=True,text=True,timeout=90)
  assert 's VERIFIED' in z.stdout;verified=True;newunsat+=1
  (R/f'class{i}.cnf.gz').write_bytes(gzip.compress(cnf.read_bytes(),mtime=0));(R/f'class{i}.drat.gz').write_bytes(gzip.compress(drat.read_bytes(),mtime=0))
  removed=remove(i)
 ans.append(dict(id=i,frequency=freq[i],gain=g,removed=removed,P=P_i,status=r,verified=verified,cap=cap,cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest() if verified else None,drat_sha256=hashlib.sha256(drat.read_bytes()).hexdigest() if verified else None))
 state[i]=r;attempt[i]=a+1;tests+=1
 q=priority(i)
 if q>=0:heapq.heappush(H,(-q,i,gain[i],attempt[i]))
 if tests%25==0:
  print('tests',tests,'new verified unsat',newunsat,'remaining',sum(alive),'last gain',g,'cap',cap,'sec',round(time.monotonic()-start,1),flush=True)
  json.dump(ans,open('/tmp/a373-parent-five-slice-live-weighted-results.json','w'))
print('END tests',tests,'new verified unsat',newunsat,'remaining',sum(alive),flush=True)
json.dump(ans,open('/tmp/a373-parent-five-slice-live-weighted-results.json','w'))
with open('/tmp/a373-parent-five-slice-live-weighted-survivors.txt','w') as f:
 for r,z in enumerate(rows):
  if alive[r]:print(*z[:3],file=f)
