"""One free-halo bridge between fixed-colored root components.
Unknown free orbit may receive a star color only after checking ALL
its normalized rare repairs for compatibility. Exact finite test.
"""
from roots_global import *
from functools import lru_cache
from collections import Counter,defaultdict
from pathlib import Path
def solve(N,pa,pb):
 bad,RK,exc,R=go(N,pa,pb);st=time.monotonic();P=[5**i for i in range(N)]
 def code(h):return sum(a*p for a,p in zip(h,P))
 data={code(h):h for h in R};keys={u:key(h)for u,h in data.items()};idx={k:i for i,k in enumerate(RK)};parent=list(range(len(idx)));size=[1]*len(idx)
 ix={u:idx[k]for u,k in keys.items()}
 fixedgap={}
 for u,h in data.items():
  k=keys[u];g=(sum(h)-N)%5
  if k in fixedgap:assert fixedgap[k]==g
  fixedgap[k]=g
 def root(i):
  while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
  return i
 def union(a,b):
  a,b=root(a),root(b)
  if a==b:return False
  if size[a]<size[b]:a,b=b,a
  parent[b]=a;size[a]+=size[b];return True
 for u,h in data.items():
  a=ix[u]
  for x,p in zip(h,P):
   for y in range(x+1,5):
    v=u+(y-x)*p
    if v in data:union(a,ix[v])
 # Incorporate previously verified local sorting paths.
 f=Path(f'root-connect-paths-{N}.json')
 if f.exists():
  for Q in json.load(open(f)):
   h,g=tuple(Q[0]),tuple(Q[-1]);assert key(h)in idx and key(g)in idx
   for x,y in zip(Q,Q[1:]):assert sum(a!=b for a,b in zip(x,y))==1
   union(idx[key(h)],idx[key(g)])
 counts=Counter(root(i)for i in range(len(parent)));giant=max(counts,key=counts.get)
 members=defaultdict(list)
 for u,i in ix.items():members[root(i)].append(u)
 print('initial roots',len(RK),'components',len(counts),'largest',counts[giant],flush=True)
 @lru_cache(None)
 def oracle(d):
  if d in bad:return frozenset(range(5)) # inconsistent, reject
  if d in fixedgap:return frozenset([fixedgap[d]])
  # All phases and translations, normalized rare inverse check.
  w=[0]
  for a in d[1:]:w.append((w[-1]-a)%5)
  w=tuple(w);gaps=set()
  for r in range(N):
   u=w[r:]+tuple((a+1)%5 for a in w[:r])
   if u[0]in u[1:]:continue
   for q in range(5):
    v=tuple((a+q)%5 for a in u)
    if word_source(v)is not None:gaps.add((sum(v)-N)%5)
  return frozenset(gaps)
 used={} # free halo orbit -> (depth/component)
 bridges=[];num=Counter();tested=0
 for roundid in range(2):
  todo=[(c,us)for c,us in members.items()if root(c)!=root(giant)]
  for comp,us in todo:
   if root(comp)==root(giant):continue
   found=False
   for u in us[:min(5,len(us))]:
    h=data[u];opts=[]
    for i,(a,p) in enumerate(zip(h,P)):
     for b in range(5):
      if a==b:continue
      vcode=u+(b-a)*p;mid=None;reject=False
      # Search two-edit paths to another already colored root;
      # construct the intermediate word only after finding a target.
      for j,(c,q)in enumerate(zip(h,P)):
       if j==i:continue
       for e in range(5):
        if c==e:continue
        wcode=vcode+(e-c)*q
        g=ix.get(wcode)
        if g is None or root(g)==root(comp):continue
        if mid is None:
         v=h[:i]+(b,)+h[i+1:]
         if not free(v):reject=True;break
         vd=key(v);gap=(sum(v)-N)%5
         if vd in used and used[vd][0]!=gap:reject=True;break
         G=oracle(vd);tested+=1
         if G and G!={gap}:reject=True;break
         mid=v,vd,gap
        v,vd,gap=mid
        w=data[wcode]
        assert sum(x!=y for x,y in zip(v,w))==1
        if vd==key(h)or vd==key(w):continue
        if vd in used:union(comp,used[vd][1])
        used[vd]=gap,comp;union(comp,g);bridges.append((h,v,w));num['bridges']+=1;found=True;break
       if found or reject:break
      if found:break
     if found:break
    if found:break
  counts=Counter(root(i)for i in range(len(parent)));giant=max(counts,key=counts.get)
  print('round',roundid,'components',len(counts),'largest',counts[giant],'bridges',len(bridges),'oracle tests',tested,'sec',round(time.monotonic()-st,3),flush=True)
 json.dump(bridges,open(f'halo-bridges-{N}.json','w'))
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):solve(n,pa,pb)
