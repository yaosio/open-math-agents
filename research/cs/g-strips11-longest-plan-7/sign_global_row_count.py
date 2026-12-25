# Count distinct actual transition graphs, not label representatives.
from collections import defaultdict,Counter
from itertools import product
from math import prod
import sys,time
A=sorted((int(p)//2,int(e)//2) for p,e in (l.split() for l in open(sys.argv[1])))
n=1+max(max(a) for a in A);N=1<<n;FULL=(1<<(2*n))-1
G=[[p for p,e in A if e==i] for i in range(n)]
T=[[sum(1<<u for u in range(N)if u>>i&1==s)for s in [0,1]]for i in range(n)]
def ant(s): 
 out=[]
 for a in sorted(set(s),key=lambda x:-x.bit_count()):
  if not any(a&b==a for b in out):out.append(a)
 return tuple(sorted(out))
rows=[]
for i,g in enumerate(G):
 d=defaultdict(set)
 for e in product(range(2),repeat=len(g)):
  if len(set(e))!=2:continue
  for p in product(range(2),repeat=len(g)):
   m=[0,0];s=0
   for a,b,j in zip(p,e,g):m[b]|=T[j][a];s|=1<<(2*j+a)
   key=(m[0]&T[i][1],m[1]&T[i][0]);d[key].add(s)
 rows.append(Counter(ant(v) for v in d.values()))
 print('row',i,'distinct',len(d),'coverage types',len(rows[-1]),flush=True)
order=sorted(range(n),key=lambda i:len(rows[i]))
suffix=[0]*(n+1)
for j in range(n-1,-1,-1):
 s=suffix[j+1]
 for opts in rows[order[j]]:
  for a in opts:s|=a
 suffix[j]=s
D={(0,):1};t=time.monotonic()
for j,i in enumerate(order):
 new=defaultdict(int);suf=suffix[j+1]
 for old,c0 in D.items():
  for choices,c1 in rows[i].items():
   s=ant(a|b for a in old for b in choices if a|b|suf==FULL)
   if s:new[s]+=c0*c1
 D=new
 print('after row',i,'coverage states',len(D),'distinct surviving graphs',sum(D.values()),'seconds',time.monotonic()-t,flush=True)
print('exact distinct balanced graphs',D.get((FULL,),0),flush=True)
