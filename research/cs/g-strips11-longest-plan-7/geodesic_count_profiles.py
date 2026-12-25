"""Count all shortest flip-count vectors without enumerating path words."""
from collections import deque,Counter
import sys
def profile(path):
 A=[tuple(map(int,l.split()))for l in open(path)];N=128
 G=[[]for _ in range(N)];R=[[]for _ in range(N)]
 for u in range(N):
  for i in range(7):
   v=u^(1<<i);e=2*i+(v>>i&1)
   if any(ee==e and u>>(p//2)&1==p%2 for p,ee in A):G[u].append(v);R[v].append(u)
 def dist(G,start):
  D={start:0};q=deque([start])
  while q:
   u=q.popleft()
   for v in G[u]:
    if v not in D:D[v]=D[u]+1;q.append(v)
  return D
 D=dist(G,0);goal=max(D,key=D.get);length=D[goal];Q=dist(R,goal)
 F=[Counter()for _ in range(N)];F[0][(0,)*7]=1
 for t in range(length):
  for u in range(N):
   if D.get(u)==t and D[u]+Q.get(u,999)==length:
    for v in G[u]:
     if D.get(v)==t+1 and D[v]+Q.get(v,999)==length:
      i=(u^v).bit_length()-1
      for c,w in F[u].items():
       d=list(c);d[i]+=1;F[v][tuple(d)]+=w
 print(path,'goal',goal,'length',length,'vectors',len(F[goal]),'words',sum(F[goal].values()))
 for c,w in F[goal].most_common(12):print(c,w)
 # near-record odd count profiles: extend one flip, then normalize
 # within goal-bit classes. Weight according to number of old words.
 candidates=Counter()
 for c,w in F[goal].items():
  for i in range(7):
   d=list(c);d[i]+=1;g=goal^(1<<i)
   if sum(d)==51:
    norm=tuple(sorted([d[j]for j in range(7)if g>>j&1])+sorted([d[j]for j in range(7)if not(g>>j&1)]))
    candidates[(g.bit_count(),norm)]+=w
 print('normalized 51-profile candidates',len(candidates))
 for (h,c),w in candidates.most_common(12):print(h,c,w)
 return candidates
if __name__=='__main__':
 out=profile(sys.argv[1]if len(sys.argv)>1 else 'paper-base.rules')
 with open('count-profile-candidates.txt','w')as f:
  for(h,c),w in out.most_common():print(h,','.join(map(str,c)),w,file=f)
