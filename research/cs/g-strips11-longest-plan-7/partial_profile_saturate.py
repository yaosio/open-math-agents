"""New concrete high-D3 guides. Preserve a hard partial target while
changing many action rules at once via capped 1-Lipschitz potentials."""
from collections import deque,Counter
from pathlib import Path
from random import Random
import sys,itertools
rng=Random(80398);n=7;N=128
ALL=[(p,e)for p in range(14)for e in range(14)if p!=e]
T=[sum(1<<s for s in range(N)if (s>>(p//2)&1)==p%2)for p in range(14)]
M=[T[p]&T[e^1]for p,e in ALL]
def bfs(A):
 d={0:0};q=deque([0]);r=[[]for e in range(14)]
 for p,e in A:r[e].append(p)
 while q:
  u=q.popleft()
  for i in range(7):
   v=u^(1<<i);e=2*i+(v>>i&1)
   if v not in d and any((u>>(p//2)&1)==p%2 for p in r[e]):d[v]=d[u]+1;q.append(v)
 return d
def prof(d,k):
 best=(-1,0,0)
 for S in itertools.combinations(range(7),k):
  m=sum(1<<i for i in S);v={}
  for s,z in d.items():v[s&m]=min(v.get(s&m,255),z)
  b,h=max((z,s)for s,z in v.items());best=max(best,(b,m,h))
 return best
def saturate(d,targets):
 # each potential envelope H is max of ordinary 1-Lipschitz
 # Hamming cones centered on a target set. Cap distance by H.
 r=[min(d.get(s,1000),max(max(0,B+shape*((s&m)^h).bit_count())for B,m,h,shape in targets))for s in range(N)]
 bad=[0]*14
 for u in range(N):
  for i in range(n):
   v=u^(1<<i)
   if r[v]>r[u]+1:bad[2*i+(v>>i&1)]|=1<<u
 return frozenset(a for a,m in zip(ALL,M)if not m&bad[a[1]])
def write(A,d):
 g=max(d,key=d.get)
 p=Path('answer-partial-profile-saturation.txt')
 p.write_text('vars 7\n'+''.join(f'action {("+" if a%2 else "-")}{a//2+1} {("+" if e%2 else "-")}{e//2+1}\n'for a,e in sorted(A))+'start 0000000\ngoal '+format(g,'07b')[::-1]+'\n')
def run():
 A=frozenset(tuple(map(int,l.split()))for l in Path('partial-profile-best-803.rules').read_text().splitlines())
 d=bfs(A);B,m,h=prof(d,3);g=max(d,key=d.get);print('seed D3',B,m,h,'full',d[g],g,flush=True)
 pool={A};seen={A};hist=Counter();best=0;high=[]
 for i in range(350):
  a=rng.choice(tuple(pool));z=bfs(a)
  # Random minimal subset preserving the target partial reach and
  # a selected full hard endpoint whenever possible.
  endpoint=max(z,key=z.get);x=set(a);v=list(x);rng.shuffle(v)
  for e in v:
   if rng.randrange(3)==0:continue
   x.remove(e);dd=bfs(x)
   if min((q for u,q in dd.items()if u&m==h),default=255)==255 or endpoint not in dd:x.add(e)
  a=frozenset(x);d=bfs(a);b=min((z for s,z in d.items()if s&m==h),default=255)
  assert b>=B and b<255
  g=max(d,key=d.get);D=d[g]
  cand=[a]
  for s in (-1,0,1):
   cand.append(saturate(d,[(b,m,h,s)]))
   for t in (-1,0,1):cand.append(saturate(d,[(b,m,h,s),(D,127,g,t)]))
  for q in cand:
   if q in seen:continue
   seen.add(q);dd=bfs(q);g=max(dd,key=dd.get);dmax=dd[g]
   if min((z for u,z in dd.items()if u&m==h),default=255)<B:raise ValueError('bad potential')
   hist[dmax]+=1
   if dmax>=49:pool.add(q);high.append(q)
   if dmax>best:best=dmax;print('BEST',best,'size',len(q),'pool',len(pool),'graphs',len(seen),flush=True)
   if dmax>=51:write(q,dd);return
 print('DONE unique',len(seen),'max',best,'high',len(high),'hist',sorted(hist.items()),flush=True)
 with open('partial-profile-saturated-high.txt','w')as f:
  for a in high:print(' '.join(f'{p},{e}'for p,e in sorted(a)),file=f)
if __name__=='__main__':run()
