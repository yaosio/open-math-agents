"""Extract independently verified contract posets from published 29-comparison
certificate. The author checker is reused with attribution. Analyze optimal
small-state substitutions and bottleneck paths, not assume 29 is optimal.
"""
import sys,json,collections
from pathlib import Path
sys.path.insert(0,'upstream-cremer/code/verifier')
import verify_rs_algorithm as V
from projection_bound import below,static,reduce
from fast_projection import known,guard
from rank2 import exact_extreme

def audit(path,output):
 prog=V.link(V.parse(Path(path).read_text()))
 stats=V.check(prog,strict_claims=True);assert stats['worst_case']==29
 order=V.topological_order(prog);pre={prog.root.name:[0]*prog.root.arity};P={};children={}
 for f in order:
  P[f.name]=tuple(pre.pop(f.name));b=f.body
  br=[(V.add_relation(P[f.name],b.x,b.y),b.then),(V.add_relation(P[f.name],b.y,b.x),b.els)] if isinstance(b,V.If) else [(P[f.name],b)]
  children[f.name]=[(s.callee.name if isinstance(s,V.Call) else None) for _,s in br]
  for Q,s in br:V.check_stmt(f,Q,s,pre)
 base={};improved={};bounds={};oracle={};prefix={prog.root.name:0};hist=collections.Counter()
 for f in order:
  for x in children[f.name]:
   if x is not None:prefix[x]=max(prefix.get(x,0),prefix[f.name]+isinstance(f.body,V.If))
 for f in reversed(order):
  name=f.name;Q=P[name];k=f.doc_i+1;extra=isinstance(f.body,V.If)
  base[name]=extra+max(base.get(x,0) for x in children[name])
  candidate=extra+max(improved.get(x,0) for x in children[name])
  v=exact_extreme(Q,k)
  if v is None and len(reduce(Q,k)[0])<=12:v=known(Q,k,False)
  if v is not None:
   assert v<=candidate,(name,v,candidate)
   if v<candidate:hist['improved small contracts']+=1
   oracle[name]=v;candidate=min(candidate,v)
  improved[name]=candidate
  hist['functions']+=1
  hist['small exact known']+=v is not None
  hist['critical 29-depth']+=prefix[name]+candidate==29
  hist['critical exact known']+=prefix[name]+candidate==29 and v is not None
  if v is not None:bounds[name]=v
  else:
   # A 28-budget rejection certificate for a contract is not a global
   # 29 lower bound, but pinpoints the existing strategy's obstruction.
   b=28-prefix[name]
   if prefix[name]+candidate>28:
    ok,w=guard(Q,k,b,4,True)
    if ok:bounds[name]=b+1;hist['critical contract refuted at 28 budget']+=1
 print('root original',base[prog.root.name],'after exact substitutions',improved[prog.root.name],'counts',dict(hist),flush=True)
 rows=[]
 for f in order:
  name=f.name;n=f.arity;k=f.doc_i+1
  row={'name':name,'n':n,'k':k,'P':P[name],'prefix':prefix[name],'upper':improved[name],'lower':bounds.get(name),'exact_oracle':oracle.get(name),'children':children[name]}
  rows.append(row)
  if prefix[name]+improved[name]==29 and n>=13:print('critical big contract',name,n,k,'prefix',prefix[name],'upper',improved[name],'lower',bounds.get(name),'children',children[name],flush=True)
 json.dump(rows,open(output,'w'),indent=1)

if __name__=='__main__':audit(sys.argv[1],sys.argv[2])
