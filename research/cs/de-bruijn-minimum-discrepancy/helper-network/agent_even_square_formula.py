"""Fixed formula switch patterns suggested by K=12,14,16 solutions."""
from itertools import product
from collections import Counter,defaultdict
def table(k):
 m=k//2;S=[]
 if m%2==0:
  S=['1010','1100']+['1000']*(m-4)+['1001','1011']+['0001']*m
 else:
  S=['1010','1101']+['1000']*(m-4)+['1001','1010']+['0001']*(m-2)+['0100','0001']
 assert len(S)==k
 return [[int(x)for x in w]for w in S]
def trace(k):
 m=k//2;a=k-5;C=k-2;beta=m-2;S=table(k)
 q=t=b=0;z=(1,)*k;seen={}
 while (q,t,b)not in seen:
  seen[q,t,b]=z
  s=S[q][b*2+(t%2 if b==0 else t//2)]
  v=t^(2 if b==0 else 1)if s else t
  if s:
   X=(C if t&2 else beta)if b==0 else(0 if t&1 else beta)
   Y=(C if v&2 else beta)if b==0 else(0 if v&1 else beta)
   z=tuple(z[h]+int(h==(X+q+1)%k)-int(h==(Y+q+1)%k)for h in range(k))
  q,t,b=(q if b==0 else(q+1)%k),v,1-b
 assert (q,t,b)==(0,0,0)and z==(1,)*k and len(seen)==8*k,(k,q,t,b,len(seen))
 assert seen[0,3,0]==tuple(1+int(h==C)-int(h==0)for h in range(k))
 assert any(seen[q,0,0]==(1,)*k for q in range(1,k,2))
 return seen
def check(k,fast=True):
 a=k-5;C=k-2;beta=k//2-2;Z=trace(k)
 for (q,t,b),z0 in Z.items():
  z=tuple(z0[(h+q)%k]for h in range(k))
  x=C if t&2 else beta;y=0 if t&1 else beta
  raw=[a+1,0,x,y,beta]+[h for h in range(1,a+1)if h!=beta]
  if b:cats=[(0,[(1,),(1,),(1,),(0,),(0,)]+[(0,1)]*(len(raw)-5))]
  else:cats=[(0,[(0,)]*len(raw)),(0,[(1,)]+[(0,)]*(len(raw)-1)),(0,[(1,),(1,),(0,),(0,),(0,)]+[(0,1)]*(len(raw)-5)),(-1,[(1,),(1,),(1,),(1,),(0,1)]+[(0,1)]*(len(raw)-5))]
  for dq,opts in cats:
   O=[{(x+d+dq)%k for d in ds}for x,ds in zip(raw,opts)]
   assert min(z)>=0 and sum(z)==k
   for h in range(k):assert z[h]<=sum(h not in ds for ds in O),(k,q,t,b,z,O,h)
   # Intervals without deficit have automatic lower bound; only consider negative delta.
   neg=[h for h in range(k)if z[h]<1]
   for h in range(k):
    I=set();delta=0
    for l in range(1,k-1):
     i=(h+l-1)%k;I.add(i);delta+=z[i]-1
     if l>=2 and delta<0:assert sum(ds<=I for ds in O)>=-delta,(k,q,t,b,z,O,I,delta)
 return True
if __name__=='__main__':
 for k in range(8,81,2):
  try:check(k);print(k,'PASS',flush=True)
  except AssertionError as e:print(k,'FAIL',e,flush=True)
