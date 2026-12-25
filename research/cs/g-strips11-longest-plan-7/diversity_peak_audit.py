"""Independent exact BFS and signed/reversal isomorphism audit of saved high-score graphs."""
from pathlib import Path
from collections import deque
from saturation_pair_orbits import isos,rev,rule_set
def diameter(A):
 adj=[[]for _ in range(128)]
 for u in range(128):
  for p,e in A:
   if (u>>(p//2)&1)==p%2 and (u>>(e//2)&1)!=e%2:adj[u].append(u^(1<<(e//2)))
  adj[u]=list(set(adj[u]))
 best=0;ss=zz=0
 for s in range(128):
  D={s:0};q=deque([s])
  while q:
   u=q.popleft()
   for v in adj[u]:
    if v not in D:D[v]=D[u]+1;q.append(v)
  d=max(D.values())
  if d>best:best=d;ss=s;zz=next(v for v,x in D.items()if x==d)
 return best,ss,zz
known=[]
for p in Path('.').glob('guide-*.rules'):
 try:A=rule_set(p)
 except Exception:continue
 known.append((str(p),A))
R=[];h={}
for p in sorted(Path('.').glob('diversity-peak-60*.rules')):
 A=rule_set(p);d,s,g=diameter(A);assert d>=49
 match=next((q for q,B in known+R if len(A)==len(B)and(isos(A,B)or isos(A,rev(B)))),None)
 h[d]=h.get(d,0)+1
 if match is None:
  q=f'guide-diversity-{len(R):03}-{d}.rules';B=frozenset((p^(s>>(p//2)&1),e^(s>>(e//2)&1))for p,e in A)
  Path(q).write_text(''.join(f'{p} {e}\n'for p,e in sorted(B)));R.append((q,B));print('NEW guide',q,'distance',d,'goal',s^g,'rules',len(A),flush=True)
print('Peak files',sum(h.values()),'diameter histogram',h,'new nonisomorphic guides',len(R),flush=True)
