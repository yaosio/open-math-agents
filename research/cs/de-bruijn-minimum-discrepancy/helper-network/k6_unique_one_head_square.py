"""Finite structured search: unique-one source, square with edits on head and tail.
Reject orbit overlaps with ordinary marker and widened square charts before DFS.
"""
from itertools import product
from collections import Counter
from functools import lru_cache
from agent_verify_double_pair import F,orbit,star,shift,safe
from agent_double_pair_sparse import free,key
K=6;N=5;U=(1,)*K

def reservations(N):
 out=set()
 for T in product((0,1),repeat=N-1):
  if 0 not in T:continue
  for h in (1,2,3):out.add(key((h,)+T,K))
  m=T.index(0);rest=T[m+1:]
  if sum(rest)<3:continue
  n=rest.index(1);t=rest[n+1:];i=t.index(1);t1=t[:i]+(4,)+t[i+1:]
  for u,v in product(range(2),repeat=2):out.add(key((2,)+(1,)*m+(4 if u else 0,)+(0,)*n+(5 if v else 1,)+t,K))
  for h,b,e in ((3,t,3),(3,t1,3),(2,t1,3),(2,t1,0)):out.add(key((h,)+(0,)*n+(5,)+b+(e,)+(2,)*m,K))
 return out
R=reservations(N)

def solve(j,C,D):
 Q=[];A=[]
 for u,v in product(range(2),repeat=2):
  w=[2]+[0]*(N-1);w[0]=C if u else 2;w[j]=D if v else 0;w=tuple(w);A.append(w);Q.append(orbit(w,K))
 keys={key(w,K)for w in A}
 if any(len(o)!=K*N for o in Q)or len(keys)!=4 or keys.intersection(R)!={key(A[0],K)}:return None
 @lru_cache(None)
 def ok(q,t,b,z):
  # safety interval includes pre mark; b0 spans previous j cut up to head,
  # b1 head cut to j cut. Each buffer constant on that segment.
  phases=range(q*N+1,q*N+j+1) if b else range((q-1)*N+j+1,q*N+1)
  return all(safe(Q[t][p%(K*N)],z,K)for p in phases)
 S=[-1]*(4*K);path=[];nodes=0
 def dfs(q,t,b,z,vis,avail):
  nonlocal nodes
  nodes+=1
  if nodes>800000:return None
  if not ok(q,t,b,z):return False
  v=(q*4+t)*2+b
  if vis>>v&1:return len(path)==8*K and q==0 and t==0 and b==0 and z==U and avail==3
  vis|=1<<v;path.append((q,t,b,z));p=q*N+(j if b else 0);bit=1 if b else 2;h=q*4+2*b+(t//2 if b else t%2);old=S[h]
  for s in ([old]if old>=0 else[1,0]):
   S[h]=s;t2=t^bit if s else t;zz=list(z)
   if s:zz[(Q[t][p][0]+1)%K]+=1;zz[(Q[t2][p][0]+1)%K]-=1
   if min(zz)<0:continue
   av=avail|((1<<(q%2))if not b and t==0 and z==U and not s else 0)
   ans=dfs((q+1)%K if b else q,t2,1-b,tuple(zz),vis,av)
   if ans is True:return True
   if ans is None:break
  S[h]=old;path.pop();return False
 ans=dfs(0,0,0,U,0,0)
 print(j,C,D,'ans',ans,'nodes',nodes,flush=True)
 if not ans:return None
 # find constant-star free exits on unused phases from actual square.
 B={(q,t,b):z for q,t,b,z in path};E=[]
 for t,orb in enumerate(Q):
  for p,w in enumerate(orb):
   q,i=divmod(p,N);b=1 if 0<i<=j else 0
   if i>j:q=(q+1)%K
   z=B[q,t,b]
   if i in (0,j):
    qq=p//N;h=qq*4+(2 if i==j else 0)+(t//2 if i==j else t%2)
    if S[h]:continue
   for h in range(K):
    if h==w[0]:continue
    x=(h,)+w[1:]
    if key(x,K) in R|keys or not free(x,K):continue
    zz=list(z);zz[(w[0]+1)%K]+=1;zz[(h+1)%K]-=1;zz=tuple(zz)
    if min(zz)>=0 and sorted(zz)in([1]*K,[0]+[1]*(K-2)+[2]):E.append((t,p,w,z,x,zz))
 return A,S,path,E
if __name__=='__main__':
 for j,C,D in product((1,2,3),(4,5),(1,2,3,4,5)):
  a=solve(j,C,D)
  if a:print('SOLUTION',a[0],a[1],a[3],flush=True)
