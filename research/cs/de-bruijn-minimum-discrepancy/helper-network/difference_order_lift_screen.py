"""Test all symbol permutations of three EXACT order-3 k6 DB cycles as a
difference sequence for order4. This is a small restricted screen, NOT
an unrestricted case enumeration. Integrate and rotate to its unique 0^4
run, require balanced W and necessary width<=4 before a contact solve.
"""
import json,itertools
from collections import Counter
from contact_metric_solver import solve
def db(w,k,n):
 return len(w)==k**n and len({tuple(w[(i+j)%len(w)]for j in range(n))for i in range(len(w))})==len(w)
def integrate(D,k,n):
 w=[];a=0
 for d in D:w.append(a);a=(a+d)%k
 assert not a
 t=next(i for i in range(len(D))if all(D[(i+j)%len(D)]==0 for j in range(n-1)))
 return [(x-w[t])%k for x in w[t:]+w[:t]]
def width(w,k,n):
 c=[0]*k;lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
 for x in w:
  c[x]+=1
  for y in range(k):
   if y==x:continue
   a,b=max(x,y),min(x,y);d=c[a]-c[b]
   lo[a][b]=min(lo[a][b],d);hi[a][b]=max(hi[a][b],d)
   if hi[a][b]-lo[a][b]>n:return False
 return True
out=[]
for case in json.load(open('contact-metric-6.json')):
 if 'S' not in case:continue
 S=case['S'];k=6;n=4;assert db(S,k,n-1)
 stats=Counter()
 for perm in itertools.permutations(range(k)):
  D=[perm[a]for a in S];W=integrate(D,k,n);stats['permutations']+=1
  if len(set(W.count(a)for a in range(k)))!=1:continue
  stats['balanced']+=1
  if not width(W,k,n):continue
  stats['width']+=1
  r=solve(W,k,n,cap=2);stats[str(r['status'])]+=1
  if 'S' in r:assert db(r['S'],k,n);out.append({'W':W,**r})
 print(stats,flush=True)
json.dump(out,open('difference-order4-6-screen.json','w'))
