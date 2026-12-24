import sys
from pathlib import Path
sys.path.insert(0,'upstream-cremer/code/verifier')
import verify_rs_algorithm as V
p=Path(sys.argv[1]);prog=V.link(V.parse(p.read_text()));stats=V.check(prog)
print('checked n/k/cost',prog.root.arity,V.root_rank(prog)+1,stats['worst_case'],file=sys.stderr)
fs=V.topological_order(prog);idx={f.name:i for i,f in enumerate(fs)}
def stmt(s):
 if isinstance(s,V.Call):return 'C '+str(idx[s.callee.name])+' '+str(int(s.flip))+' '+str(len(s.args))+' '+' '.join(map(str,s.args))
 return 'R '+str(s.pos)
print(len(fs),idx[prog.root.name])
for f in fs:
 b=f.body
 if isinstance(b,V.If):print('I',b.x,b.y,stmt(b.then),stmt(b.els))
 else:print('S',stmt(b))
