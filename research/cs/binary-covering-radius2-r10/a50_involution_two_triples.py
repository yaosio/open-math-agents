from itertools import combinations
from collections import Counter
import json
# V1=<1,2,4>, V2=<1,8,16>, intersection <1>.
cases=[(1,8,[0,2,4],[0,1,16]),(2,1,[0,1,4],[0,8,16]),(2,8,[0,1,4],[0,1,16])]
R=[]
for k,(a,b,A,B) in enumerate(cases):
 allowed=({x^y^t for i,x in enumerate(A)for y in A[:i]for t in (0,a)}|{x^y^t for i,x in enumerate(B)for y in B[:i]for t in (0,b)})-{a,b}
 assert len(allowed)==11
 Y0=[a]*3+[b]*3
 L=[]
 for M in combinations(sorted(allowed),10):
  Y=Y0+[x for x in range(1,32)if x not in M and x not in (a,b)]
  assert len(Y)==25
  c=Counter(x^y for i,x in enumerate(Y)for y in Y[:i])
  if min(c[d]for d in range(1,32))>=8:L.append(Y)
 name=f'a50-invol5-33-{k}'
 with open(name+'-stage0.in','w')as f:
  for Y in L:print(*(v for y in Y for v in(y,0)),file=f)
 R.append(dict(m=6,base=A+B,name=name,profiles=len(L)))
 print(k,a,b,len(L))
json.dump(R,open('a50-invol5-33-records.json','w'))
