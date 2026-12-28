"""Exact reachable-value frontier by backward minimum thresholds.
No floating point; maximize exact k-one formulas via dynamic recurrence."""
import sys,time,collections

def upper(K):
 E=[0,1]
 for k in range(2,K+1):E.append(max(max(E[a]+E[k-a],E[a]*E[k-a]) for a in range(1,k)))
 return E

def thresholds(K,T,E):
 L=[None]*(K+1);L[K]=T;counts=[0,0]
 def update(k,x):
  if L[k] is None or x<L[k]:L[k]=x
 for k in range(K,1,-1):
  if L[k] is None:continue
  z=L[k]
  for a in range(1,k//2+1):
   b=k-a
   if E[a]+E[b]>=z:
    counts[0]+=1;update(a,max(1,z-E[b]));update(b,max(1,z-E[a]))
   if E[a]*E[b]>=z:
    counts[1]+=1;update(a,(z+E[b]-1)//E[b]);update(b,(z+E[a]-1)//E[a])
 return L,counts

def enumerate_frontier(K,T,cap=20_000_000,verbose=True):
 E=upper(K);L,counts=thresholds(K,T,E);F=[[] for _ in range(K+1)];F[1]=[1];pairs=0;t=time.perf_counter()
 from bisect import bisect_left
 for k in range(2,K+1):
  z=L[k]
  if z is None:continue
  s=set()
  for a in range(1,k//2+1):
   b=k-a;u,v=F[a],F[b]
   if not u or not v:continue
   if E[a]+E[b]>=z:
    for x in u[bisect_left(u,z-E[b]):]:
     lb=bisect_left(v,z-x);pairs+=len(v)-lb;s.update(x+y for y in v[lb:])
   if E[a]*E[b]>=z:
    for x in u[bisect_left(u,(z+E[b]-1)//E[b]):]:
     lb=bisect_left(v,(z+x-1)//x);pairs+=len(v)-lb;s.update(x*y for y in v[lb:])
   if len(s)>cap: raise RuntimeError('frontier cap at cost %d'%k)
  F[k]=sorted(s)
  if verbose and (k%5==0 or k==K):print('k',k,'min',z,'max',E[k],'size',len(s),'cum_pairs',pairs,'sec',round(time.perf_counter()-t,3),flush=True)
 return E,L,F,pairs,counts
if __name__=='__main__':
 n=int(sys.argv[1]) if len(sys.argv)>1 else 45;K=2*n-1;T=2**n;E,L,F,P,C=enumerate_frontier(K,T)
 print('target',T,'reachable',T in F[K],'frontier size',len(F[K]),'all frontier values',sum(map(len,F)),'pair iter',P,'active splits',C)
