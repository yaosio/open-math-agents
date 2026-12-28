"""Rebuild mixed proof for 12-vertex tournaments without 3 disjoint TT4s.
Independently check every constituent template via verify_templates.py.
"""
import itertools,json,sys,tempfile,hashlib
from pathlib import Path
import verify_templates as v
case=sys.argv[1];j=json.load(open(sys.argv[2]));assert j['status']=='UNSAT';out=sys.argv[3];C=itertools.combinations
assert case in ('source','mixed')
lat=j['initial_latin']+j['templates'];mat=j['initial_match'];T=list(C(range(12),3));ti={t:i+67 for i,t in enumerate(T)}
with tempfile.TemporaryDirectory() as td:
 p=Path(td)/'l.cnf';v.regen(12,case,'latin12',lat,p);l=p.read_text().splitlines()[1:];p=Path(td)/'m.cnf';v.regen(12,case,'match12',mat,p);m=p.read_text().splitlines()[1:]
base=len(v.normal(12,case))+8*len(T);assert l[:base]==m[:base]
part=[]
# independent partition enumeration by lexicographic group order.
for A in C(range(12),4):
 if 0 not in A:continue
 rem=sorted(set(range(12))-set(A))
 for B in C(rem,4):
  if min(rem) not in B:continue
  D=sorted(set(rem)-set(B));part.append(' '.join(str(ti[t]) for g in [A,B,D] for t in C(g,3))+' 0')
assert len(part)==5775 and len(set(part))==5775
# Each no-factor clause says at least one triangle in at least one of those
# groups is cyclic. True iff that partition is not three transitive fours.
cl=l[:base]+part+l[base:]+m[base:]
s=f'p cnf 286 {len(cl)}\n'+'\n'.join(cl)+'\n';Path(out).write_text(s);print(case,'no3',len(part),'Latin',len(lat),'match',len(mat),'CNF clauses',len(cl),hashlib.sha256(s.encode()).hexdigest())
