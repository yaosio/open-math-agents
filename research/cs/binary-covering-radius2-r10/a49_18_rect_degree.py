"""Exact necessary rectangle-degree inequalities over cross-excess histograms."""
from collections import Counter,defaultdict
from math import comb
import json,time
def hist(E,c,hi=9):
 if c==0:
  if E==0:yield []
  return
 for n in range(E//c+1):
  for h in hist(E-n*c,c-1,hi):
   yield h+[n]
def tests(N,E,minS,maxm,lower):
 out=defaultdict(Counter);rows=defaultdict(list)
 for h in hist(E,maxm-1):
  S=sum(h[i-1]for i in range(1,maxm,2));energy=sum(i*i*h[i-1]for i in range(1,maxm))
  if S<minS or S%4!=2 or energy<lower or (energy+E)%4:continue
  out[S]['hist']+=1
  r=sorted([i+1 for i in range(1,maxm)for j in range(h[i-1])],reverse=True)
  deg=[comb(x,2)for x in r];R=sum(deg)//2
  cap=lambda i,j:min(r[i],r[j])//2
  fail=False
  for k in range(1,len(r)+1):
   ins=sum(cap(i,j)for i in range(k)for j in range(i))
   D=sum(deg[:k])
   if D-ins>R or D>2*ins+sum(min(deg[j],sum(cap(i,j)for i in range(k)))for j in range(k,len(r))):
    out[S]['top reject']+=1;fail=True;break
  if not fail:
   rows[S].append(h);out[S]['rem']+=1
 return out,rows
o,r=tests(512,46,18,10,134)
for s,c in sorted(o.items()):print(s,c,'max r survivors',Counter(max(i+2 for i,x in enumerate(h) if x)for h in r[s]))
json.dump(r,open('a49-18-rect-hist-survivors.json','w'))
