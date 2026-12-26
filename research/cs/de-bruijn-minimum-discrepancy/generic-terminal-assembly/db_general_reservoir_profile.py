"""General alphabet test for the reservoir with r=k, lo_1=0,
lo_j=j for 2<=j<=floor(k/2). Forced = some cut misses an adjacent pair;
all nonpure forced admit uniform, all free admit every star transfer.
Count forced orbits with no one-edit free neighbor."""
import itertools,sys,time,collections,numpy as np
from db_reservoir_domains_fast import domains
def miss(w,k):
 N=len(w);first=[N]*k;last=[-1]*k
 for i,a in enumerate(w):first[a]=min(first[a],i);last[a]=i
 return any(last[a]<0 and last[(a+1)%k]<first[(a-1)%k]for a in range(k))
def go(n,k):
 st=time.perf_counter();lo=[0]+list(range(2,k//2+1))
 # No enumeration of reservoir compositions: orbit phase safety of
 # uniform and stars follows analytically; classify single rep.
 L=k**n;m=k**(n-1);F=lambda s:s%m*k+(s//m+1)%k
 W=np.empty((L,n),np.int8);x=np.arange(L,dtype=np.int64)
 for j in range(n):W[:,j]=(x//k**(n-1-j))%k
 del x
 oid=np.full(L,-1,np.int32);O=[];forced=[];free=[]
 for s in range(L):
  if oid[s]>=0:continue
  q=len(O);O.append(s);a=s
  while oid[a]<0:oid[a]=q;a=F(a)
  assert a==s
  (forced if miss(W[s],k)else free).append(q)
 ff=set(free);ps=[k**(n-1-i)for i in range(n)];iso=[];degree=collections.Counter()
 for o in forced:
  s=O[o];w=W[s];N=set()
  for p,a in zip(ps,w):
   for b in range(k):
    if b!=a:
     t=int(oid[s+(b-int(a))*p])
     if t in ff:N.add(t)
  degree[len(N)]+=1
  if not N:iso.append(tuple(map(int,w)))
 print(n,k,'orbits',len(O),'forced',len(forced),'free',len(free),'isolated',len(iso),'support sizes',dict(collections.Counter(len(set(w))for w in iso)),'degree lowest',sorted(degree.items())[:8],'sec',round(time.perf_counter()-st,3),flush=True)
 print('isolated examples',iso[:12],flush=True)
if __name__=='__main__':
 for n,k in map(lambda p:map(int,p.split(',')),sys.argv[1:]):go(n,k)
