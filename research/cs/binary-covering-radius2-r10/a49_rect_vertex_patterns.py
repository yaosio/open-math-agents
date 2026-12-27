"""Necessary colored-degree graphic sequences from exact affine intersection patterns."""
from itertools import combinations,combinations_with_replacement,product
from collections import Counter
from functools import lru_cache
from math import comb
import json,time
@lru_cache(None)
def shapes(n):
 out=set()
 def gen(A,k):
  if len(A)==n:
   c=Counter(Counter(x^y for x,y in combinations(A,2)).values());out.add(tuple(c[i]for i in range(1,5)));return
  for x in range(1,1<<k):
   if x not in A:gen(A+[x],k)
  gen(A+[1<<k],k+1)
 gen([0],0);return sorted(out)
def graphic(d):
 d=sorted(d,reverse=True);n=len(d)
 if sum(d)%2 or (d and d[0]>=n):return False
 pref=0
 for k in range(1,n+1):
  pref+=d[k-1]
  if pref>k*(k-1)+sum(min(k,x)for x in d[k:]):return False
 return True
def check(h):
 # h stores positive excess multiplicities e=1..9
 r=sorted([i+2 for i,x in enumerate(h)for _ in range(x)],reverse=True);nh=sum(x>=4 for x in r)
 R=Counter(r);D=[]
 for v,n in R.items():
  T=[]
  for p in shapes(v):
   if sum(p)>len(r)-1:continue
   if sum(p[1:])>nh-(v>=4):continue
   if any(p[c-1]>sum(x>=2*c for x in r)-1 for c in range(2,5)if p[c-1]):continue
   T.append(p)
  if not T:return False,0
  D.append((v,list(combinations_with_replacement(T,n))))
 N=0
 for case in product(*(T for v,T in D)):
  N+=1
  P=[(v,p)for (v,T),pp in zip(D,case)for p in pp]
  # Global number of physical-plane/shift-plane incidence pairs: each contributes four vertex planes.
  planes=sum(sum(comb(c,2)*p[c-1]for c in range(2,5))//3 for v,p in P)
  if planes%4:continue
  if any(not graphic([p[c-1]for v,p in P if v>=2*c]) for c in range(1,5)):continue
  # distinct repeated neighbors, and all neighbors, obey graphical condition.
  if not graphic([sum(p[1:])for v,p in P if v>=4]):continue
  if not graphic([sum(p)for v,p in P]):continue
  # At each heavy vertex, possible number of heavy-heavy unique + repeated incident edges
  # constrained by availability of other total unique / multi degrees.
  return True,N
 return False,N
if __name__=='__main__':
 R=json.load(open('a49-18-rect-hist-survivors.json'));out={};start=time.monotonic()
 for s in ['18','22','26']:
  st=Counter();surv=[]
  for h in R[s]:
   ok,n=check(h);st['shape combos']+=n
   if ok:st['remain']+=1;surv.append(h)
   else:st['reject']+=1
  print(s,st,'heavy count survivors',Counter(sum(h[2:])for h in surv),'sec',time.monotonic()-start,flush=True);out[s]=surv
 json.dump(out,open('a49-rect-vertex-survivors.json','w'))
