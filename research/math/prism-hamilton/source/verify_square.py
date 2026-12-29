'''Direct square-smoothing transfer certificate (independent direct path traversal).'''
import json,pathlib
p=pathlib.Path(__file__).resolve().parents[1]/'notes/square-certificate.json'
E=[(z+i,z+(i+1)%4) for z in (0,4) for i in range(4)]+[(i,i+4) for i in range(4)]+[(i,i+8) for i in range(8)]
P=[(0,1),(2,3),(4,5),(6,7)]
rows=json.loads(p.read_text());seen=set()
for r in rows:
 mask,b=r['mask'],r['long'];assert mask not in seen and 1<=mask<=14 and 0<=b<1<<len(E);seen.add(mask)
 for c in (0,1):
  adj=[[] for _ in range(16)]
  for i,(u,v) in enumerate(E):
   if b>>i&1==c:adj[u].append(v);adj[v].append(u)
  assert all(len(adj[u])==2 for u in range(8))
  expected=sorted(P[i] for i in range(4) if mask>>i&1==c)
  got=[];used=set()
  for x in range(8,16):
   if not adj[x] or x in used:continue
   assert len(adj[x])==1; prev=-1;cur=x
   while cur<8 or cur==x:
    assert cur not in used;used.add(cur);q=[u for u in adj[cur] if u!=prev];assert len(q)==1;prev,cur=cur,q[0]
   assert cur not in used;used.add(cur);got.append((x-8,cur-8))
  assert sorted(got)==expected and set(range(8))<=used
assert seen==set(range(1,15))
print('PASS: all 14 nonmonochrome smoothing boundary colorings exactly lift to square; reflection supplies the other noncrossing pairing.')
