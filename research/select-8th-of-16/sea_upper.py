"""Extract independent verified upper contracts from the MIT-licensed
Dörrer et al. SEA 2025 optimal algorithms (pinned source in SOURCES.md).
Never assume doc-comment relations; derive preconditions through calls.
"""
import sys,struct,json
from pathlib import Path
sys.path.insert(0,'upstream-cremer/code/verifier')
import verify_rs_algorithm as V
from disk_oracle import normalize
from projection_bound import TABLE

out=json.load(open('upper-oracle.json'));total=0
for path in sorted(Path('upstream-sea/logs/backward/algorithms').glob('*.rs')):
 n,i=map(int,path.stem.split('_'))
 if n<13 or n>15 or i<2:continue
 prog=V.link(V.parse(path.read_text()));stats=V.check(prog)
 order=V.topological_order(prog);pre={prog.root.name:[0]*prog.root.arity};states={};children={}
 for f in order:
  P=tuple(pre.pop(f.name));states[f.name]=(P,f.doc_i+1);b=f.body
  br=[(V.add_relation(P,b.x,b.y),b.then),(V.add_relation(P,b.y,b.x),b.els)] if isinstance(b,V.If) else [(P,b)]
  children[f.name]=[(s.callee.name if isinstance(s,V.Call) else None) for _,s in br]
  for Q,s in br:V.check_stmt(f,Q,s,pre)
 cost={}
 for f in reversed(order):
  cost[f.name]=int(isinstance(f.body,V.If))+max(cost.get(x,0) for x in children[f.name])
 assert cost[prog.root.name]==stats['worst_case']==TABLE[n][i]
 added=0
 for name,(P,k) in states.items():
  P,k=normalize(P,k)
  if len(P)>12:out.append((path.name,name,P,k,cost[name]));added+=1
 total+=added
 print(path.name,'verified',len(order),'functions','upper',stats['worst_case'],'large',added,'doc warnings',stats['claims_not_implied'],flush=True)
json.dump(out,open('sea-upper.json','w'))
with open('sea-upper.bin','wb') as f:
 for _,__,P,k,v in out:f.write(struct.pack('<BBB16H',len(P),k,v,*P,*([0]*(16-len(P)))))
print('added',total,'combined',len(out),flush=True)
