"""Direct integer metric reconstruction from one uniform contact.
No linear solver needed. A generator shift r coprime to k whose contact
is valid at all translates gives a spanning Cayley cycle.
"""
from collections import defaultdict
from math import gcd
from agent_difference_lift import verify

def direct(W,k,n=3):
 L=len(W);P=[];C=[0]*k;Q=defaultdict(list)
 lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
 for t,a in enumerate(W):
  P.append(C[:]);context=tuple((W[(t+i)%L]-a)%k for i in range(1,n-1));Q[context].append(t);C[a]+=1
  for a in range(k):
   for b in range(k):
    lo[a][b]=min(lo[a][b],C[a]-C[b]);hi[a][b]=max(hi[a][b],C[a]-C[b])
 assert len(set(C))==1
 checked=0
 for group in Q.values():
  for t in group:
   for u in group:
    r=(W[t]-W[u])%k
    if not r or gcd(r,k)!=1:continue
    if P[t][0]-P[t][r]-P[u][-r%k]+P[u][0]!=n:continue
    checked+=1
    v=[P[t][a]-P[u][(a-r)%k]for a in range(k)]
    H={0:[0]*k};j=0
    for _ in range(k-1):
     H[(j+r)%k]=[H[j][a]+v[(a-j)%k]for a in range(k)];j=(j+r)%k
    d=[[H[a][b]-H[a][a]for b in range(k)]for a in range(k)]
    if any(not 0<=d[a][b]<=n or d[a][b]+d[b][a]!=n for a in range(k) for b in range(k)if a!=b):continue
    if any(not -lo[(a-j)%k][(b-j)%k]<=d[a][b]+d[j][a]-d[j][b]<=n-hi[(a-j)%k][(b-j)%k] for j in range(k)for a in range(k)for b in range(k)if a!=b):continue
    ok,ct,S=verify(W,k,n,d);assert ok
    return {'d':d,'S':S,'ct':ct,'uniform contact':[r,t,u],'candidates checked':checked}
 return {'candidates checked':checked}
if __name__=='__main__':
 import sys,json,time
 for f in sys.argv[1:]:
  q=json.load(open(f));t=time.monotonic();r=direct(q['W'],q['k'],q['n'])
  print(f,{a:b for a,b in r.items()if a not in ('d','S','ct')},round(time.monotonic()-t,6))
