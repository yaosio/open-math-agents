"""Find a short path of free orbits with two distinct voltages per
edge. Four such edges give all five net star-depth differences by
Cauchy-Davenport. This does not itself connect all forced orbits."""
import sys,itertools,collections,time,numpy as np
from db_voltage_parallel import decode
def go(n,k):
 L=k**n;m=L//k
 oid=np.full(L,-1,np.int32);reps=[]
 for s in range(L):
  if oid[s]>=0:continue
  o=len(reps);reps.append(s);a=s
  while oid[a]<0:
   oid[a]=o;a=a%m*k+(a//m+1)%k
 forced=np.zeros(len(reps),np.bool_)
 for w in itertools.product(range(k-2),repeat=n):
  a=0
  for x in w:a=a*k+x
  forced[oid[a]]=True
 masks={};W={}
 for tail in range(m):
  nodes=[int(oid[tail+a*m])for a in range(k)]
  for a in range(k):
   x=nodes[a]
   if forced[x]:continue
   for b in range(a+1,k):
    y=nodes[b]
    if x==y or forced[y]:continue
    d=(b-a)%k;s,t=tail+a*m,tail+b*m
    if x>y:x1,y1,d,s,t=y,x,(-d)%k,t,s
    else:x1,y1=x,y
    e=x1,y1
    if masks.get(e,0)&1<<d:continue
    masks[e]=masks.get(e,0)|1<<d
    W[x1,y1,d]=(s,t)
 adj=collections.defaultdict(list)
 for (x,y),v in masks.items():
  if v.bit_count()>1:adj[x].append((y,v));adj[y].append((x,v))
 def dfs(path):
  if len(path)==5:return path
  for y,_ in adj[path[-1]]:
   if y not in path:
    z=dfs(path+[y])
    if z:return z
  return None
 best=None
 # prefer all representatives with long common zeros
 for x in sorted(adj,key=lambda x:reps[x]):
  best=dfs([x])
  if best:break
 print('order',n,'path',None if not best else [''.join(map(str,decode(reps[x],n,k)))for x in best],flush=True)
 if not best:return
 for x,y in zip(best,best[1:]):
  a,b=sorted((x,y))
  for d in range(k):
   if (a,b,d)in W:
    s,t=W[a,b,d]
    if x>y:s,t=t,s;d=(-d)%k
    print(' ',d,''.join(map(str,decode(s,n,k))),''.join(map(str,decode(t,n,k))),flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):go(n,5)
