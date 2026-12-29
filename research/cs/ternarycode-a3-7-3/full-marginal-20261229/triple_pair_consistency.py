"""Full centered pair-array consistency from exact balanced triple atlas.
R=0 only. Every triple marginal is 3/4, with eight deficit cells.
Domains are actual centered, oriented 3x3 counts, not just moment costs.
"""
from itertools import combinations,product
from pathlib import Path
from collections import defaultdict,Counter
import sys
P=Path('../scratch-cache');atlas=defaultdict(list)
for l in (P/'balanced-triple-full-marginals.txt').read_text().splitlines():
 a,b,c,x,y,z,g=map(int,l.split());atlas[a,b,c].append((x,y,z,g))
E=list(combinations(range(7),2));I={e:i for i,e in enumerate(E)};T=list(combinations(range(7),3));TE=[[I[e] for e in combinations(t,2)] for t in T]
from functools import lru_cache
@lru_cache(None)
def dec(id):
 n=[12-(id>>(2*i)&3) for i in range(9)];r=[sum(n[3*i:3*i+3]) for i in range(3)];c=[sum(n[i::3]) for i in range(3)]
 def norm(v):a,b,c=v;return a*a+b*b+c*c-a*b-a*c-b*c
 h,k=norm(r),norm(c);f=(9*sum(x*x for x in n)-10004-2*(h+k))//6;Q=sum(i*j*n[3*i+j] for i in range(3) for j in range(3))%3
 assert (r[1]+2*r[2])%3==(c[1]+2*c[2])%3==0 and r[1]<=r[2] and c[1]<=c[2]
 return n,r,c,f,Q
signs=[[1]+list(x) for x in product((1,2),repeat=5)]
def qcost(p,ids):
 q=[(-a)%3 for a in p];edges=[dec(x)[4] for x in ids];total=0
 for o in range(7):
  S=[i for i in range(7) if i!=o];local={i:k for k,i in enumerate(S)};c=sum(q[i] for i in S)
  for s in signs:
   v=(c+2*sum(edges[k]*s[local[i]]*s[local[j]] for k,(i,j) in enumerate(E) if o not in (i,j)))%3
   total+=(0,2,1)[v]
 return total
# Candidate moment profiles from R=0, exclude a2^6,a8 by analytic proof (still check optional).
rows=[((0,4,4,4,4,4,8),39,99),((1,5,5,5,5,5,5),36,156),((2,2,2,2,2,2,8),87,147),((2,2,5,5,5,5,5),45,153),((2,5,5,5,5,5,5),42,210)]
for p,F2,F6 in rows:
 opts=[atlas[tuple(p[i] for i in t)] for t in T];dom=[None]*21
 for te,op in zip(TE,opts):
  for k,j in enumerate(te):
   a={x[k] for x in op};dom[j]=a if dom[j] is None else dom[j]&a
 nodes=leaves=passQ=0;seen=set();examples=[]
 def prop(d):
  while True:
   change=False
   Fs=[{dec(x)[3] for x in a} for a in d]
   if any(not a for a in Fs):return None
   lo=sum(map(min,Fs));hi=sum(map(max,Fs))
   if not lo<=F2<=hi:return None
   for j,a in enumerate(d):
    b={x for x in a if lo-min(Fs[j])+dec(x)[3]<=F2<=hi-max(Fs[j])+dec(x)[3]}
    if not b:return None
    if b!=a:d[j]=b;change=True
   for te,op in zip(TE,opts):
    good=[x for x in op if all(x[k] in d[j] for k,j in enumerate(te))]
    if not good:return None
    for k,j in enumerate(te):
     a={x[k] for x in good}
     if a!=d[j]:d[j]=a;change=True
   if not change:return d
 def dfs(d):
  global nodes,leaves,passQ
  nodes+=1;d=prop(d)
  if d is None:return
  if all(len(a)==1 for a in d):
   ids=tuple(next(iter(a)) for a in d);leaves+=1;c=qcost(p,ids)
   if c>F6:return
   passQ+=1
   # signatures enough to examine actual assignments. Save all unless huge.
   if passQ<=10000:examples.append((ids,c))
   return
  j=min((j for j in range(21) if len(d[j])>1),key=lambda j:len(d[j]));
  for x in sorted(d[j]):
   e=d.copy();e[j]={x};dfs(e)
 dfs(dom);print('PROFILE',p,F2,F6,'nodes',nodes,'consistent arrays',leaves,'passes exact Q',passQ,flush=True)
 import json
 (P/('triple-pair-consistency-'+str(p[0])+'-'+str(F2)+'.json')).write_text(json.dumps({'p':p,'F2':F2,'F6':F6,'nodes':nodes,'leaves':leaves,'passQ':passQ,'examples':examples}))
