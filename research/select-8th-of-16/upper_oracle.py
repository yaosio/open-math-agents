"""Derive upper-bound contracts from independently verified public Rust
certificate call DAGs. No small-table substitution; these are actual
constructive upper bounds. Include both V8(16) and adjacent V7(16).
"""
from pathlib import Path
import sys,struct,json
sys.path.insert(0,'upstream-cremer/code/verifier')
import verify_rs_algorithm as V
from projection_bound import reduce
from disk_oracle import normalize

def extract(path):
 prog=V.link(V.parse(path.read_text()));stats=V.check(prog,strict_claims=True)
 order=V.topological_order(prog);pre={prog.root.name:[0]*prog.root.arity};states={};children={}
 for f in order:
  P=tuple(pre.pop(f.name));states[f.name]=(P,f.doc_i+1);b=f.body
  br=[(V.add_relation(P,b.x,b.y),b.then),(V.add_relation(P,b.y,b.x),b.els)] if isinstance(b,V.If) else [(P,b)]
  children[f.name]=[(s.callee.name if isinstance(s,V.Call) else None) for _,s in br]
  for Q,s in br:V.check_stmt(f,Q,s,pre)
 cost={}
 for f in reversed(order):
  cost[f.name]=int(isinstance(f.body,V.If))+max(cost.get(x,0) for x in children[f.name])
 assert cost[prog.root.name]==stats['worst_case']
 print(path.name,'checked functions',len(order),'upper',stats['worst_case'],flush=True)
 return [(name,P,k,cost[name]) for name,(P,k) in states.items()]

out=[]
for folder in ['V8_16_le29','V7_16_le28']:
 for f in Path('upstream-cremer/certificates',folder).glob('*.rs'):
  for name,P,k,v in extract(f):
   P,k=normalize(P,k)
   if len(P)>12:out.append((f.name,name,P,k,v))
with open('upper-oracle.json','w') as f:json.dump(out,f)
with open('upper-oracle.bin','wb') as f:
 for _,__,P,k,v in out:f.write(struct.pack('<BBB16H',len(P),k,v,*P,*([0]*(16-len(P)))))
print('large normalized certified upper contracts',len(out),flush=True)
