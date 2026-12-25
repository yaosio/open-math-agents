"""Exact transition-graph quotient for fixed directed multigraph, balanced source/target signs.
Count unique row tuples by grouping labels per enabled-mask pair and DP on coverage antichains.
Each physical graph occurs once; suffix completion counts support independent rank intervals.
"""
from collections import defaultdict,Counter
from itertools import product
from math import prod
import sys,time
def ant(s):
 out=[]
 for a in sorted(set(s),key=lambda x:-x.bit_count()):
  if not any(a&b==a for b in out):out.append(a)
 return tuple(sorted(out))
def build(A,n):
 N=1<<n;FULL=(1<<(2*n))-1
 G=[[p for p,e in A if e==i] for i in range(n)]
 T=[[sum(1<<u for u in range(N)if u>>i&1==s)for s in [0,1]]for i in range(n)]
 rows=[]
 for i,g in enumerate(G):
  d={}
  for e in product(range(2),repeat=len(g)):
   if len(set(e))!=2:continue
   for p in product(range(2),repeat=len(g)):
    m=[0,0];a=[0,0];s=0
    for x,y,j in zip(p,e,g):m[y]|=T[j][x];a[y]|=1<<(2*j+x);s|=1<<(2*j+x)
    key=(m[0]&T[i][1],m[1]&T[i][0])
    if key not in d:d[key]=[set(),a]
    d[key][0].add(s)
  rows.append([(key,ant(v[0]),v[1])for key,v in sorted(d.items())])
 order=sorted(range(n),key=lambda i:len(rows[i]))
 suffix=[0]*(n+1)
 for j in range(n-1,-1,-1):
  s=suffix[j+1]
  for _,opts,_ in rows[order[j]]:
   for a in opts:s|=a
  suffix[j]=s
 states=[[(0,)]];trans=[]
 for j,i in enumerate(order):
  nxt={};layer=[]
  for old in states[-1]:
   rr=[]
   for _,choices,_ in rows[i]:
    s=ant(a|b for a in old for b in choices if a|b|suffix[j+1]==FULL)
    rr.append(nxt.setdefault(s,len(nxt)) if s else -1)
   layer.append(rr)
  trans.append(layer);states.append(list(nxt))
 counts=[None]*(n+1);counts[n]=[int(FULL in s)for s in states[n]]
 for j in range(n-1,-1,-1):
  counts[j]=[sum(counts[j+1][k]for k in row if k>=0)for row in trans[j]]
 return order,rows,trans,counts
def write(A,n,path):
 t=time.monotonic();order,rows,trans,counts=build(A,n)
 with open(path,'w') as f:
  print(n,counts[0][0],file=f)
  for j,i in enumerate(order):
   print(i,len(rows[i]),len(trans[j]),file=f)
   for (m0,m1),_,(a0,a1) in rows[i]:
    print(m0&((1<<64)-1),m0>>64,m1&((1<<64)-1),m1>>64,a0,a1,file=f)
   for row in trans[j]:
    print(*(k if k>=0 and counts[j+1][k] else -1 for k in row),file=f)
   print(*counts[j],file=f)
  print(*counts[n],file=f)
 print('unique graphs',counts[0][0], 'states',[len(x)for x in counts],'setup seconds',time.monotonic()-t)
 return counts[0][0]
if __name__=='__main__':
 A=sorted((int(p)//2,int(e)//2) for p,e in (l.split() for l in open(sys.argv[1])))
 write(A,1+max(max(a) for a in A),sys.argv[2])
