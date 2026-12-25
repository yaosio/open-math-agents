"""Exact pair-orbit portfolio for fixed saturated template and all starts.
Each normalized start has an explicit target list of untested orbit reps.
A goal only counted on EXACT GOAL marker. Cap means unknown, never excluded.
"""
from pathlib import Path
from collections import defaultdict
import json,sys,time,subprocess,concurrent.futures,re
template=sys.argv[1];guide=sys.argv[2];workers=int(sys.argv[3]);cap=int(sys.argv[4]);wall=int(sys.argv[5])
root=Path(template.replace('.rules','-allstarts'));root.mkdir(exist_ok=True)
R=json.loads(Path(sys.argv[6] if len(sys.argv)>6 else template.replace('.rules','-pair-orbits.json')).read_text())
G=defaultdict(list);mult={}
for s,t,m in R:G[s].append(s^t);mult[s,s^t]=m
def normalize(file,s):
 out=[]
 for l in Path(file).read_text().splitlines():
  p,e=map(int,l.split());out.append((p^(s>>(p//2)&1),e^(s>>(e//2)&1)))
 return ''.join(f'{p} {e}\n'for p,e in out)
def existing(s):
 log=root/f'{s:03}.log'
 if not log.exists():return set()
 return {int(m[1])for l in log.read_text().splitlines()if(m:=re.match(r'EXACT GOAL (\d+)$',l))}
def run(s):
 # prior complete start0 results are valid for all its representatives
 verified={'saturated-guide-scc-rewire49.rules':'exact-saturated-guide-scc-rewire49-allodd.log','saturated-guide-fw-4.rules':'exact-saturated-guide-fw-4-allodd.log'}
 for i in range(3):verified[f'saturated-guide-scc-rewire49-reachup-{i:03}.rules']=f'reachup-scc49-{i:03}-start0.log'
 if s==0 and template in verified and Path(verified[template]).read_text().splitlines()[-1].startswith('EXHAUSTED all template subsets'):
  return s,0,len(G[s]),sum(mult[s,g]for g in G[s]),0
 already=existing(s);remaining=sorted(set(G[s])-already)
 if not remaining:return s,0,len(already),sum(mult[s,g]for g in already),0
 if Path('answer-prefix-beam.txt').exists()or any(Path('.').glob('answer-*.txt')):return s,99,len(already),sum(mult[s,g]for g in already),0
 b=root/f'{s:03}.rules';a=root/f'{s:03}-guide.rules';p=root/f'{s:03}.goals';log=root/f'{s:03}.log'
 b.write_text(normalize(template,s));a.write_text(normalize(guide,s));p.write_text(''.join(f'{g}\n'for g in remaining))
 with log.open('a')as o:
  z=subprocess.run(['timeout',str(wall),'./edge_delete_goal_portfolio','7','51',str(b),'-1',str(cap),'1','',str(a),str(p)],stdout=o,stderr=subprocess.STDOUT)
 done=existing(s);N=[int(m[1])for l in log.read_text().splitlines()if(m:=re.search(r'PORTFOLIO DONE .* nodes (\d+)',l))]
 return s,z.returncode,len(done),sum(mult[s,g]for g in done),sum(N)
t=time.monotonic();done=covered=nodes=0
print('candidate pair orbits',len(R),'starts',len(G),'pair multiplicity',sum(m for s,t,m in R),flush=True)
# easy/high-reach starts first by few candidate targets
with concurrent.futures.ThreadPoolExecutor(max_workers=workers)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,s)for s in sorted(G,key=lambda s:(len(G[s]),s))]):
  s,rc,d,m,k=f.result();done+=d;covered+=m;nodes+=k
  print('START',s,'rc',rc,'exact',d,'of',len(G[s]),'total orbits',done,'of',len(R),'pairs',covered,'nodes',nodes,'wall',time.monotonic()-t,flush=True)
print('DONE orbits',done,'of',len(R),'pairs',covered,'of',sum(m for s,t,m in R),'nodes',nodes,'wall',time.monotonic()-t,flush=True)
