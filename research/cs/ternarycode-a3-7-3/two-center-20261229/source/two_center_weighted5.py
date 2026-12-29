"""Odd weighted cycles over common signs: sum(slack) >= common-coordinate count."""
import json,sys,itertools
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots'];V=[(x,cats[k][0],cats[k][1]) for k,x,sg in slots]
tri=set(map(tuple,json.load(open('/tmp/a373-weighted-triangles.json'))));ordinary=set(map(tuple,json.load(open('/tmp/a373-two-center-xor.json'))['five_cycles']))
K=set(map(tuple,json.load(open('/tmp/a373-projection-k5-reduced.json'))))
F=set()
for T in range(1,16):
 t=T.bit_count()
 if t<2:continue
 W=[(x,p,s) for x,p,s in V if s&T==T]
 adj={x:{} for x,p,s in W}
 for (x,p,s),(y,q,u) in itertools.combinations(W,2):
  b=sum(a!=b for a,b in zip(p,q))+(s|u).bit_count()-3
  if 0<=b<t:adj[x][y]=b;adj[y][x]=b
 seen=set()
 for a in adj:
  def extend(path,cost):
   last=path[-1]
   if len(path)==5:
    c=adj[last].get(a)
    if c is None or c+cost>=t or path[1]>last:return
    Q=tuple(sorted(path))
    if Q in seen:return
    seen.add(Q)
    if Q in ordinary or Q in K or any(q in tri for q in itertools.combinations(Q,3)):return
    F.add(Q)
    return
   for y,c in adj[last].items():
    if y<=a or y in path or cost+c>=t:continue
    extend(path+[y],cost+c)
  extend([a],0)
 print(T,'vertices',len(W),'fives',len(seen),'new cumulative',len(F),flush=True)
print('weighted five-cycle cuts additional to earlier triangle/forced5/K5 cuts:',len(F))
json.dump(sorted(F),open('/tmp/a373-weighted-five.json','w'))
