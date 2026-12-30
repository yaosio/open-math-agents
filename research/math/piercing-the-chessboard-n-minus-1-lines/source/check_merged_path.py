"""Check if an abstract multiset status path is realizable by actual straight strips.
Linear rational arithmetic, all line permutations allowed each rank.
A SAT model gives exact rational strip parameters, not a full cover witness.
"""
import re,sys,itertools
import z3 as Z
from rank_merge_automata import build_merge
W=6;P=build_merge(W);ids=P['status'];S=list(itertools.product(range(W),repeat=2))
path=[]
for line in open(sys.argv[1]):
 if re.match(r'^\d+ \d+ \d+ \d+$',line):path.append(tuple(map(int,line.split()[:3])))
 if line.startswith('extra '):path.append(tuple(map(int,line.split()[1:])))
assert path
s=Z.Solver();lines=[]
for i in range(3):
 m,b=Z.Reals(f'm{i} b{i}');t=Z.Bool(f'swap{i}');s.add(m>0,m<1);lines.append((m,b,t))
for r,state in enumerate(path):
 clauses=[]
 for perm in set(itertools.permutations(state)):
    constraints=[]
    for j,k in enumerate(perm):
       m,b,t=lines[j];w=(1+m)/2
       for i,(x,y) in enumerate(S):
          # actual center (r+x,r+y); swapping is a fixed per-line orientation.
          v=Z.If(t,(r+x)-m*(r+y)-b,(r+y)-m*(r+x)-b)
          z=ids[k][i]
          constraints.append(v< -w if z==0 else Z.And(-w<v,v<w) if z==1 else w<v)
    clauses.append(Z.And(*constraints))
 s.add(Z.Or(*clauses))
s.set(timeout=60000);res=s.check()
print('ranks',len(path),'n',len(path)+W-2,'realization',res)
if res==Z.sat:print(s.model())
if res==Z.unknown:print(s.reason_unknown())
