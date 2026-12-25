"""Exact saturation union for the completed sparse four-row portfolios."""
import row_family_saturation as r
from itertools import combinations
from math import prod
from pathlib import Path
t=[tuple(i for i in range(14)if s>>i&1)for s in range(1,1<<14)if s.bit_count()==4]
S={tuple(sorted((2*i,2*i+1,2*j,2*j+1)))for i,j in combinations(range(7),2)}
D={t[i]for i in (100,250,500,750,900)}
for f in ('four-row-scc49-two-vars-scheduler.log','four-row-paper-two-vars-scheduler.log'):
 assert Path(f).read_text().splitlines()[-1].startswith('DONE 21 of 21')
for i in (100,250,500,750,900):
 assert Path(f'four-row-scc49-diverse-{i}.log').read_text().splitlines()[-1].startswith('DONE templates 1 ')
def boxes(M,Ks):
 out=[]
 for K in Ks:
  B=[0 if e in K else M[e]for e in range(14)];R=r.reach(B);a=[]
  for e in range(14):
   if e in K:a.append(frozenset(range(r.F)));continue
   allowed=sum(1<<u for u in range(r.N)if R[u]>>(u^(1<<(e//2)))&1 and r.OLD[e]>>u&1)
   z=frozenset(i for i,m in enumerate(r.opt[e])if (m&B[e])==B[e]and not(m&~allowed));assert z;a.append(z)
  out.append(tuple(a))
 return out
A=boxes(r.read('guide-scc-rewire49.rules'),sorted(S|D));B=boxes(r.read('guide-fw-4.rules'),sorted(S))
for name,Z in [('new49',A),('paper50',B),('combined',A+B)]:
 val,info=r.count(Z);print(name,len(Z),'boxes','sum',sum(prod(map(len,b))for b in Z),'exact union labeled',val,'cache',info)
