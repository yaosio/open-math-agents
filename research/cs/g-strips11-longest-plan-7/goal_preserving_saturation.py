"""Constructive move in objective space, not random action perturbation.
Given distance labels d and a reachable partial goal R of distance B,
cap d by a 1-Lipschitz Hamming-shaped function equal to B on R. Every
action respecting the capped potential can be safely added without spoiling
the B lower bound for R. Saturation may unlock new full completions.
Deletion then saturation can move far in rule space while preserving a
hard partial requirement.
"""
import itertools,time,collections,json
from rank_sat import BASE,bfs,outlit
from cut_cegis import Cube
C=Cube(7);N=128
Asets=[BASE]+[{tuple(map(int,z.split(',')))for z in s.split()}for s in open('lift-high49.txt')]
def profile(d):
 best=[(-1,None)]*8
 for m in range(1,N):
  k=m.bit_count();vals={}
  for s,ds in d.items():
   b=s&m;vals[b]=min(vals.get(b,1000),ds)
  B=max(vals.values());b=max(vals,key=vals.get)
  if B>best[k][0]:best[k]=(B,(m,b))
 return best
def sat(d,B,mask,bits,shape):
 r=[min(d.get(s,1000),max(0,B+shape*((s&mask)^bits).bit_count()))for s in range(N)]
 viol=[0]*14
 for u in range(N):
  for j in range(7):
   v=u^(1<<j)
   if r[v]>r[u]+1:viol[2*j+(v>>j&1)]|=1<<u
 return frozenset(a for i,a in enumerate(C.A)if not C.SM[i]&viol[a[1]])
def show(a,d,g):
 print('BEST',d[g],'goal',g,'actions',len(a),' '.join(outlit(p)+'>'+outlit(e)for p,e in sorted(a)),flush=True)
def run():
 best=0;seen=set();cnt=collections.Counter();top=[];t=time.monotonic()
 for seed in Asets:
  for deletion in [None]+sorted(seed):
   a=seed if deletion is None else seed-{deletion}
   d,g,_=bfs(7,a)
   prof=profile(d)
   for k in range(2,8):
    B,R=prof[k]
    if B<5:continue
    m,b=R
    for shape in (-1,0,1):
     q=sat(d,B,m,b,shape)
     if q in seen:continue
     seen.add(q);dd,gg,_=bfs(7,q)
     # Independent reachable states cannot violate the preserved target bound.
     assert min((z for u,z in dd.items()if u&m==b),default=1000)>=B
     D=dd[gg];cnt[D]+=1
     if D>best:best=D;show(q,dd,gg)
     if D>=49:top.append(q)
     if D>=51:
      with open('answer-goal-saturation.txt','w')as f:
       print('vars 7',file=f)
       for p,e in sorted(q):print('action',outlit(p),outlit(e),file=f)
       print('start 0000000',file=f);print('goal',format(gg,'07b')[::-1],file=f)
      return
 print('evaluated unique',len(seen),'max',best,'high',len(top),'hist',sorted(cnt.items()),'seconds',time.monotonic()-t)
 with open('saturation-high.txt','w')as f:
  for a in top:print(' '.join(f'{p},{e}'for p,e in sorted(a)),file=f)
if __name__=='__main__':run()
