"""Try joining forced words via short local swaps with variable depth.
Internal orbits must be free, can assign depth along a path; no incompatible reuse."""
import itertools,collections,sys,random
from quaternary_seven_core import seven_core
for n in map(int,sys.argv[1:] or ['5','6','7','8','9']):
 m=4**(n-1);F=lambda s:s%m*4+(s//m+1)%4
 oid=[-1]*(4*m);O=[];free=[]
 for s in range(4*m):
  if oid[s]>=0:continue
  q=[];v=s;A=set(range(4))
  while oid[v]<0:
   oid[v]=len(O);q.append(v)
   z=v;ss=set()
   for i in range(n):ss.add(z%4);z//=4
   if len(ss)==1:A-=ss
   if ss<={0,1}:A-={0,1}
   if ss<={1,2}:A-={1,2}
   v=F(v)
  O.append(q);free.append(len(A)==4)
 d0,p0,_=seven_core(n);core=set(oid[s]for s in d0)
 p4=[4**(n-1-i)for i in range(n)]
 used={};good=0;bad=[];stats=collections.Counter()
 # Normalize with increase in lexicographic order. Greedily mark intermediate
 # orbits' colors; all forced endpoints at color 3, already processed if larger.
 for b in sorted(itertools.product((0,1),repeat=n-1),reverse=True):
  if not any(b):continue
  a=b+(0,);s=sum(x*y for x,y in zip(a,p4))
  if oid[s]in core or tuple(sorted(b,reverse=True))==b:continue
  moves=[]
  for j in range(n-1):
   if a[j]!=0:continue
   for k in [j+1] if j+1<n-1 else []:
    if a[k]!=1:continue
    # 3-step paths changing only two letters. Also possible 4-step paths.
    orig=(0,1);goal=(1,0)
    def word(t):return s+(t[0]-a[j])*p4[j]+(t[1]-a[k])*p4[k]
    Q=[orig];P={orig:None};col={orig:3}
    for t in Q:
     if t==goal:
      path=[]
      while P[t]is not None:
       if t!=goal:path.append((oid[word(t)],col[t]))
       t=P[t]
      moves.append(path)
      break
     for idx in (0,1):
      for val in range(4):
       if val==t[idx]:continue
       x=t[:idx]+(val,)+t[idx+1:]
       if x in P:continue
       u=oid[word(x)];c=(3+sum(orig)-sum(x))%4
       if x!=goal and (u in core or not free[u] or (u in used and used[u]!=c)):continue
       if x==goal and u in core:continue
       P[x]=t;col[x]=c;Q.append(x)
  if not moves:bad.append(b);continue
  path=min(moves,key=lambda p:(sum(u not in used for u,c in p),len(p)))
  # avoid conflicting colors on same orbit within path
  if len(dict(path))<len(set(path)):bad.append(b);continue
  used.update(path);good+=1;stats[len(path)]+=1
 print(n,'good',good,'bad',len(bad),'examples',bad[:6],'path lengths',stats,'intermediate',len(used),flush=True)
