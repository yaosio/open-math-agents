from pathlib import Path
from collections import deque,Counter
from random import Random
from saturation_pair_orbits import isos,rev,rule_set
rng=Random(41)
def dist(A,s,g):
 D={s:0};q=deque([s])
 while q:
  u=q.popleft()
  if u==g:return D[u]
  for p,e in A:
   if (u>>(p//2)&1)==p%2 and (u>>(e//2)&1)!=e%2:
    v=u^(1<<(e//2))
    if v not in D:D[v]=D[u]+1;q.append(v)
 return None
known=[]
for p in Path('.').glob('guide-*.rules'):
 if p.name.startswith('guide-diversity'):continue
 try:known.append((p.name,rule_set(p)))
 except:pass
R=[];seen=set();alltries=0;hist=Counter();G={}
for l in open('diversity-peak-audit.log'):
 if not l.startswith('NEW guide'):continue
 a=l.split();G[a[2]]=(int(a[4]),int(a[6]))
for f,(d,g) in G.items():
 A=rule_set(f)
 for i in range(40):
  v=list(A);rng.shuffle(v);B=set(A)
  for edge in v:
   B.remove(edge);x=dist(B,0,g)
   if x is None:B.add(edge)
   elif x>=51:
    print('POSITIVE',x,g,flush=True)
    out=Path('answer-diversity-minimal.txt')
    def lit(p):return ('+'if p%2 else '-')+str(p//2+1)
    out.write_text('vars 7\n'+''.join(f'action {lit(p)} {lit(e)}\n'for p,e in sorted(B))+'start 0000000\n'+'goal '+''.join(str(g>>i&1)for i in range(7))+'\n');raise SystemExit
  alltries+=1;B=frozenset(B)
  if B in seen:continue
  seen.add(B);x=dist(B,0,g);hist[x]+=1
  if not any(len(B)==len(C)and(isos(B,C)or isos(B,rev(C)))for _,C in known+R):
   q=f'guide-diversity-minimal-{len(R):03}-{x}.rules';Path(q).write_text(''.join(f'{p} {e}\n'for p,e in sorted(B)));R.append((q,B));print('NEW MINIMAL',q,'distance',x,'goal',g,'rules',len(B),flush=True)
print('tries',alltries,'unique raw minimal',len(seen),'distance histogram',dict(hist),'new nonisomorphic',len(R),flush=True)
