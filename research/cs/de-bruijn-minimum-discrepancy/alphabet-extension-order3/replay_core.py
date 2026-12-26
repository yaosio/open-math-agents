"""Independently confirm that the compact archived core clauses occur
in the exact generated ORIGINAL factored SAT formula, after the
first-appearance variable relabeling. Then use drat-trim on the core.
"""
from collections import Counter
import json,gzip,glob,sys
from lift_factored_bits import gen
w=json.load(open('old7.json'))
E=[tuple(w[(i+j)%len(w)]for j in range(3))for i in range(len(w))]
F,_=gen(E,4,-1,'all')
mp={};full=Counter()
for cl in F.cl:
 a=[]
 for v in cl:
  q=abs(v)
  if q not in mp:mp[q]=len(mp)+1
  a.append(mp[q]if v>0 else -mp[q])
 full[tuple(sorted(a+[0]))]+=1
def readcore():
 with gzip.open('old7-core.cnf.gz','rt')as f:
  for line in f:
   if not line or line[0]in 'cp':continue
   a=tuple(sorted(map(int,line.split())))
   if a:yield a
core=Counter(readcore())
assert all(full[k]>=v for k,v in core.items())
print('core subset verified',sum(core.values()),'of',len(F.cl),'original clauses')
