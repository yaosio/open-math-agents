"""Verified pure word clauses in one normalized mass57 branch remain
necessary after common tail isometry and restriction to the 292 heavy cases.
No transfer outside that branch or different uncovered mass.
"""
from itertools import permutations,product
from pathlib import Path
import sys,shutil
old,new,cl,base,out=sys.argv[1:6]
X={int(i):w for i,w in map(str.split,open(old))}
Y={w:int(i) for i,w in map(str.split,open(new))}
A={tuple(map(int,w[3:])) for w in X.values() if w[:3]=='000'}
B={tuple(map(int,w[3:])) for w in Y if w[:3]=='000'}
assert len(A)==len(B)==7
for p in permutations(range(4)):
 for q in product((1,2),repeat=4):
  for t in product(range(3),repeat=4):
   def g(v):return tuple((q[j]*v[p[j]]+t[j])%3 for j in range(4))
   if {g(v) for v in A}==B:break
  else:continue
  break
 else:continue
 break
else:raise AssertionError('no root isometry')
print('tail isometry',p,q,t)
def image(w):return w[:3]+''.join(map(str,g(tuple(map(int,w[3:])))))
N={i:Y.get(image(w)) for i,w in X.items()}
clauses=set();skipped=0
for l in open(cl):
 C=list(map(int,l.split()));assert C.pop()==0 and C
 Q=[]
 for x in C:
  assert abs(x) in N
  z=N[abs(x)]
  if z is None:
   if x<0:break
  else:Q.append(z if x>0 else -z)
 else:
  assert len(set(Q))==len(Q)
  clauses.add(tuple(sorted(Q)));continue
 skipped+=1
print('retained distinct clauses',len(clauses),'tautological on omitted words',skipped)
with open(base) as a,open(out,'w') as b:
 _,_,nv,nc=a.readline().split();b.write(f'p cnf {nv} {int(nc)+len(clauses)}\n');shutil.copyfileobj(a,b)
 for C in sorted(clauses):b.write(' '.join(map(str,C))+' 0\n')
