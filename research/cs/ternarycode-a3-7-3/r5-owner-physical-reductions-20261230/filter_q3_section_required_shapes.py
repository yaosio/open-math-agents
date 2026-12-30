"""Literal 34 q3 section verifier and required marked shape filter."""
import sys,itertools,collections,json
W=list(itertools.product(range(3),repeat=6))
data=json.load(open(sys.argv[1]));allowed={tuple(z) for ex,A,H,opts in data for i,z in opts}
def canoncol(vals):
 d={};s=0
 for x in vals:s=5*s+(0 if x is None else d.setdefault(x,len(d)+1))
 return s
def shape(rows):
 return min(tuple(sorted([0]+[canoncol([r.get(h) for r in p]) for h in range(6)])) for p in itertools.permutations(rows))
n=hit=0;H=collections.Counter()
for l in open(sys.argv[2]):
 A=[W[int(x)] for x in l.split()]
 assert len(A)==len(set(A))==34
 assert min(sum(x!=y for x,y in zip(v,w)) for v,w in itertools.combinations(A,2))>=3
 rows=[]
 for i,j in itertools.combinations(range(6),2):
  C=collections.Counter((x[i],x[j]) for x in A);assert len(C)==9 and min(C.values())>=3 and max(C.values())<=5
  rows.extend({i:a,j:b} for (a,b),v in C.items() if v==5)
 assert len(rows)==3
 z=shape(rows);n+=1
 if z in allowed:
  hit+=1;H[z]+=1;print(l.strip())
print('literal rows',n,'required',hit,'shape counts',sorted(H.items()),file=sys.stderr)
