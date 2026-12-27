from a50_t12_group_screen import *
from collections import defaultdict
import time
def expand(x,j):return (x&((1<<j)-1))|((x>>j)<<(j+1))
@lru_cache(None)
def margin(h,j):
 n=len(h);return tuple(h[x]+h[x^(1<<j)] for x in (expand(v,j) for v in range(n//2)))
def sub_sig(s,j):return tuple(s[expand(v,j)] for v in range(len(s)//2))
@lru_cache(None)
def join(s):
 d=len(s).bit_length()-1
 if d<=4:return feasible(s)
 m=len(s)//2
 lists=[join(sub_sig(s,j)) for j in range(d)]
 if any(not x for x in lists):return []
 base=lists[-1]
 # All marginals include last axis except base. Compare intersection with base and between chosen marginals.
 inds=[]
 for j in range(d-1):
  ix=defaultdict(list)
  for h in lists[j]:ix[margin(h,d-2)].append(h)
  inds.append(ix)
 out=[]
 for h in base:
  cand=[inds[j][margin(h,j)] for j in range(d-1)]
  if any(not c for c in cand):continue
  # choose in fixed axis order for simpler consistency checks
  chosen=[]
  def rec(j):
   if j==d-1:
    # Reconstruct unknown last-axis split from first cell
    for r in range(h[0]+1):
     x=[-1]*m;x[0]=r;ok=True
     for u in range(m):
      for b in range(d-1):
       v=u^(1<<b);w=(u&((1<<b)-1))|((u>>(b+1))<<b);q=chosen[b][w]-x[u]
       if not 0<=q<=h[v] or (x[v]!=-1 and x[v]!=q):ok=False;break
       x[v]=q
      if not ok:break
     if not ok:continue
     f=tuple(x)+tuple(h[i]-x[i] for i in range(m))
     # only full-support Walsh char not determined by coordinate marginals
     if sum(v*(1-2*(i.bit_count()%2)) for i,v in enumerate(f)) in s[-1]:out.append(f)
    return
   for v in cand[j]:
    if any(margin(v,a)!=margin(w,j-1) for a,w in enumerate(chosen)):continue
    chosen.append(v);rec(j+1);chosen.pop()
  rec(0)
 return out
if __name__=='__main__':
 for bs in [(3,12,48,192,768),(3,5,9,17,33),(1,6,24,96,384),(3,5,24,96,384)]:
  for g in (0,1,5,85):
   if rank(bs+(4095,))!=len(bs)+1:continue
   t=time.monotonic();x=join(sig(bs,g));print(bs,g,len(x),time.monotonic()-t,flush=True)
