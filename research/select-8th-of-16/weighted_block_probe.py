"""Exact small weighted-selection game on adjacent-order blocks.
A restriction of ordinary selection inputs, not a claimed full root bound.
An internally unordered pair may require a comparison only when its
member is the answer; leaf charge is then one."""
import functools,collections,time,itertools,sys
from projection_bound import below,bits,add,induced,TABLE
from disk_oracle import colors,iso
memo=collections.defaultdict(list);stats=collections.Counter()
def reduce(P,W,k):
 n=len(P);B=below(P);N=sum(W)
 sw=lambda m:sum(W[i]for i in bits(m))
 D=sum(1<<i for i in range(n)if sw(P[i])>=N-k+1)
 U=sum(1<<i for i in range(n)if sw(B[i])>=k)
 S=((1<<n)-1)^(D|U)
 if D|U:return induced(P,S),tuple(W[i]for i in bits(S)),k-sw(D)
 return P,W,k
def key(P,W,k):
 B=below(P);c,_=colors(P)
 sig=tuple(sorted((W[i],P[i].bit_count(),B[i].bit_count(),tuple(sorted((W[j],c[j])for j in bits(P[i]))),tuple(sorted((W[j],c[j])for j in bits(B[i]))))for i in range(len(P))))
 return len(P),k,sig
def wiso(P,W,Q,V):
 if P==Q and W==V:return True
 if len(P)!=len(Q):return False
 c,s=colors(P);d,t=colors(Q)
 if s!=t:return False
 n=len(P);cand=[[j for j in range(n)if c[i]==d[j]and W[i]==V[j]]for i in range(n)]
 order=sorted(range(n),key=lambda i:len(cand[i]));M={}
 def rec(k,used):
  if k==n:return True
  i=order[k]
  for j in cand[i]:
   if used>>j&1:continue
   if any(bool(P[i]>>x&1)!=bool(Q[j]>>y&1)or bool(P[x]>>i&1)!=bool(Q[y]>>j&1)for x,y in M.items()):continue
   M[i]=j
   if rec(k+1,used|1<<j):return True
   del M[i]
  return False
 return rec(0,0)
def go(P,W,k):
 P,W,k=reduce(P,W,k);n=len(P);N=sum(W);B=below(P)
 sw=lambda m:sum(W[i]for i in bits(m))
 for i in range(n):
  lo=sw(B[i]);hi=N-W[i]-sw(P[i])
  if lo+W[i]>=k and hi<k:
   return int(W[i]==2) # worst-case internal pair order, only when selected
 s=key(P,W,k)
 for Q,V,v in memo[s]:
  if wiso(P,W,Q,V):return v
 stats['nodes']+=1
 if stats['nodes']>500000:raise TimeoutError
 cls=[(W[i],P[i],B[i])for i in range(n)];seen=set();ans=100
 for i,j in itertools.combinations(range(n),2):
  if (P[i]|B[i])>>j&1:continue
  c=tuple(sorted([cls[i],cls[j]]))
  if c in seen:continue
  seen.add(c)
  a=go(add(P,i,j),W,k)+1
  if a>=ans:continue
  b=go(add(P,j,i),W,k)+1;ans=min(ans,max(a,b))
 memo[s].append((P,W,ans))
 return ans
for n in range(3,10):
 k=(n+1)//2
 t=time.monotonic()
 try:v=go((0,)*(n-1),(2,)+(1,)*(n-2),k)
 except TimeoutError:print('budget',n,stats,flush=True);break
 print('ordinary n',n,'k',k,'weighted lower',v,'exact ordinary',TABLE[n][min(k,n+1-k)-1],'nodes',stats['nodes'],'sec',round(time.monotonic()-t,2),flush=True)
