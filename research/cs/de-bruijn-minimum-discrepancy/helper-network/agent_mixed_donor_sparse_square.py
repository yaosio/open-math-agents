"""Adversarial universal safety pilot for sole-zero square with arbitrary tail order.

Choose the first two occurrences of a donor beta, having >=3 copies.
Safety is checked against mandatory markers, one retained beta after both
edits, and one occurrence of every other ordinary letter. Their unknown
positions are conservatively allowed either side of cuts; no enumeration of
T. Search only the finite 8K segment permutation, capped discovery.
"""
from functools import lru_cache
from itertools import product
from time import monotonic
import json,sys
def pilot(k,d,e,cap=200000):
 a=k-5;C=a+3;U=(1,)*k
 intervals=[tuple((h+j)%k for j in range(l))for l in range(2,k-1) for h in range(k)]
 def star(e,d):return tuple(1+int(h==e)-int(h==d)for h in range(k))
 # Mandatory positions head, sole0, donor i, donor j, retained beta, one each other B letter.
 def opts(t,cat):
  x=C if t&2 else d;y=0 if t&1 else e
  raw=[a+1,0,x,y,d,e]+[z for z in range(1,a+1)if z not in (d,e)]
  if cat=='zero':shift=[(0,)]*len(raw);q=0
  elif cat=='one':shift=[(1,)]+[(0,)]*(len(raw)-1);q=0
  elif cat=='before':shift=[(1,),(1,),(0,),(0,),(0,),(0,)]+[(0,1)]*(len(raw)-6);q=0
  elif cat=='between':shift=[(1,),(1,),(1,),(0,),(0,1),(0,)]+[(0,1)]*(len(raw)-6);q=0
  else:shift=[(1,),(1,),(1,),(1,),(0,1),(0,1)]+[(0,1)]*(len(raw)-6);q=-1
  return tuple(tuple((x+d+q)%k for d in D)for x,D in zip(raw,shift))
 @lru_cache(None)
 def constraints(t,b):
  caps=[k]*k;low=[0]*len(intervals)
  for cat in (('between',)if b else ('zero','one','before','after')):
   O=opts(t,cat)
   for h in range(k):caps[h]=min(caps[h],sum(h not in D for D in O))
   for i,I in enumerate(intervals):low[i]=max(low[i],len(I)-sum(all(x in I for x in D)for D in O))
  return tuple(caps),tuple(low)
 @lru_cache(None)
 def safe(t,b,z):
  caps,low=constraints(t,b)
  return min(z)>=0 and all(x<=u for x,u in zip(z,caps)) and all(sum(z[x]for x in I)>=v for I,v in zip(intervals,low))
 def normal(z,q):return tuple(z[(h+q)%k]for h in range(k))
 S=[-1]*(4*k);path=[];nodes=0;start=monotonic()
 def step(q,t,b,z,vis,odd_uniform):
  nonlocal nodes
  nodes+=1
  if nodes>=cap:return None
  if not safe(t,b,normal(z,q)):return False
  if t==3 and b==0 and q==0 and z!=star(C,0):return False
  if t==0 and b==0 and q%2 and z==U:odd_uniform=True
  idx=(q*4+t)*2+b
  if vis>>idx&1:return len(path)==8*k and q==0 and t==0 and b==0 and z==U and (k%2 or odd_uniform)
  vis|=1<<idx;path.append((q,t,b,z));h=q*4+b*2+(t%2 if b==0 else t//2);old=S[h]
  ans=False
  for s in ([old]if old>=0 else [1,0]):
   S[h]=s;v=t^(2 if b==0 else 1)if s else t;zz=list(z)
   if s:
    X=(C if t&2 else d)if b==0 else (0 if t&1 else e)
    Y=(C if v&2 else d)if b==0 else (0 if v&1 else e)
    zz[(X+q+1)%k]+=1;zz[(Y+q+1)%k]-=1
   ans=step(q if b==0 else(q+1)%k,v,1-b,tuple(zz),vis,odd_uniform)
   if ans is True:return True
   if ans is None:break
  S[h]=old;path.pop();return ans
 ans=step(0,0,0,U,0,False)
 print(k,d,e,'answer',ans,'nodes',nodes,'sec',round(monotonic()-start,3),flush=True)
 if ans:return {'K':k,'d':d,'e':e,'switches':S,'path':path}
if __name__=='__main__':
 out=[]
 for k in map(int,sys.argv[1:]or [7,8,9]):
  for d,e in product(range(1,k-4),repeat=2):
   if d==e:continue
   x=pilot(k,d,e)
   if x:out.append(x);json.dump(out,open('agent-mixed-donor-sparse-square.json','w'))
