"""Local structural cap on full triples through a particular ternary codeword.
Normalize center zero. Full triples correspond to support triples and an antipodal
binary-sign pair. Two distinct support triples sharing a pair demand opposite parity
on that common pair. Each pair appears <=2; equality 14 triples forces 21 opposite
parities, impossible because each support triangle parity sum is even. Therefore <=13.
Check sharpness of local bound with exact SAT.
"""
from itertools import combinations,product
from cnf_counter import CNF
from pathlib import Path
import sys,subprocess,json
S=list(combinations(range(7),3));P=list(combinations(range(7),2))
C=CNF(0);X={}
for s in S:
 q=[]
 for b,c in product((0,1),repeat=2):
  signs=(0,b,c);v=C.var();q.append(v);X[(s,signs)]=v
 for x,y in combinations(q,2):C.add(-x,-y)
for (s,a),x in X.items():
 for (t,b),y in X.items():
  if x>=y or s==t:continue
  p=tuple(sorted(set(s)&set(t)))
  if len(p)!=2:continue
  if (a[s.index(p[0])]^a[s.index(p[1])])==(b[t.index(p[0])]^b[t.index(p[1])]):C.add(-x,-y)
C.exact_groups([[x] for x in X.values()],13)
f=Path('/tmp/a373-full-triple-incidence13.cnf');C.dump(f)
if __name__=='__main__':
 with open('/tmp/a373-full-triple-incidence13.out','w') as z:r=subprocess.run([sys.argv[1],'-q','-t','10',str(f),'/tmp/a373-full-triple-incidence13.drat'],stdout=z)
 print('rc',r.returncode)
 if r.returncode==10:
  bits={int(x) for l in Path('/tmp/a373-full-triple-incidence13.out').read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
  q=[(s,a) for (s,a),x in X.items() if x in bits];W=[(0,)*7]
  for s,a in q:
   for k in (0,1):
    w=[0]*7
    for y,b in zip(s,a):w[y]=1+(b^k)
    W.append(tuple(w))
  assert len(W)==27 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(W,2))
  print('13 locally attainable');json.dump(W,open('/tmp/a373-full-triple-incidence13.json','w'))
 elif r.returncode==20:
  print('UNSAT; stronger local cap12 possible, must verify proof')
