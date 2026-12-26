"""Exact masks of possible relative star-depth changes for each
unordered pair of free increment-register orbits."""
import sys,collections,itertools,time
import numpy as np
def decode(s,n,k):
 return tuple(s//k**(n-1-i)%k for i in range(n))
def go(n,k):
 st=time.perf_counter();L=k**n;m=L//k
 oid=np.full(L,-1,np.int32);reps=[]
 for s in range(L):
  if oid[s]>=0:continue
  o=len(reps);reps.append(s);a=s
  while oid[a]<0:
   oid[a]=o;a=a%m*k+(a//m+1)%k
 # forced if any rotation has adjacent pair missing; equivalently, a rep using 0..k-3.
 forced=np.zeros(len(reps),np.bool_)
 for w in itertools.product(range(k-2),repeat=n):
  a=0
  for x in w:a=a*k+x
  forced[oid[a]]=True
 masks={};examples={}
 for tail in range(m):
  nodes=[int(oid[tail+a*m])for a in range(k)]
  for a in range(k):
   x=nodes[a]
   if forced[x]:continue
   for b in range(a+1,k):
    y=nodes[b]
    if x==y or forced[y]:continue
    d=(b-a)%k
    if x>y:x1,y1,d=y,x,(-d)%k
    else:x1,y1=x,y
    e=x1,y1
    masks[e]=masks.get(e,0)|1<<d
    if masks[e].bit_count()>1:examples[e]=(tail,a,b)
 hist=collections.Counter(v.bit_count()for v in masks.values())
 print(n,k,'free',sum(~forced),'pairs',len(masks),'parallel voltage counts',hist,'sec',round(time.perf_counter()-st,2),flush=True)
 best=sorted(masks,key=lambda e:-masks[e].bit_count())[:12]
 for x,y in best:
  print(' ',''.join(map(str,decode(reps[x],n,k))), ''.join(map(str,decode(reps[y],n,k))),[d for d in range(k)if masks[x,y]>>d&1],flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[2:]):go(n,int(sys.argv[1]))
