"""Check every listed parity conflict using independent wiring and literal distance."""
from itertools import combinations
import json,sys
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots'];S={x:(cats[k],v) for k,x,v in slots}
q=json.load(open('/tmp/a373-two-center-xor.json'))
# Reconstruct forced edges via explicit ternary support geometry independently, without stored graph.
def forced(a,b,i):
 p,u,*_=S[a][0];r,v,*_=S[b][0]
 if not(u>>i&1 and v>>i&1):return False
 # max possible distance if shared coordinate i is equal.
 max_equal=sum(x!=y for x,y in zip(p,r))+(u|v).bit_count()-1
 return max_equal==2
for field,k in [('triangles',3),('five_cycles',5)]:
 assert len({tuple(x) for x in q[field]})==len(q[field])
 for cycle in q[field]:
  assert len(set(cycle))==k
  valid=False
  for i in range(4):
   g={a:{b for b in cycle if a!=b and forced(a,b,i)} for a in cycle}
   if all(len(v)==2 for v in g.values()):
    seen={cycle[0]};todo=[cycle[0]]
    while todo:
     for b in g[todo.pop()]-seen:seen.add(b);todo.append(b)
    if len(seen)==k:valid=True;break
  assert valid,cycle
 print(field,len(q[field]),'independently verified')
