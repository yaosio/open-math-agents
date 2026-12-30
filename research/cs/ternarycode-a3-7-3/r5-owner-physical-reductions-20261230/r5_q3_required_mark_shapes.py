"""List marker shape types genuinely required in five-five survivor geometries.
All literal label assignments and known type CSP must be retained. For every
such assignment, select all overlapping q3 sections (6-coordinate marked
pair supports use <=5 axes)."""
import pathlib,sys,json,itertools
from collections import Counter,defaultdict
args=sys.argv[:];sys.argv=[args[0]]+args[1:4]+['unused']
src=pathlib.Path('r5_five_five_physical_filter.py').read_text().split('sur=[];hist=')[0]
exec(compile(src,'r5_five_five_physical_filter.py','exec'))
sys.argv=args
def shape(H):
 out=[]
 for rows in itertools.permutations(H):
  out.append(tuple(sorted(canoncol([r.get(h) for r in rows]) for h in range(7))))
 return min(out)
def known_ok(H,A):
 leaves=[i for i,(t,m) in enumerate(A) if m.bit_count()<=2]
 owner={i:[h for h in range(5) if A[i][1]>>h&1] for i in leaves}
 C={}
 for i,j in itertools.combinations(leaves,2):
  X=[H[h] for h in owner[i]];Y=[H[h] for h in owner[j]]
  if len(X)==2 or len(Y)==2:
   V={(a,b) for a,b in two_edges[signature(X,Y,i,j)] if (a>=92)==(len(X)==2) and (b>=92)==(len(Y)==2)}
  else:
   X,Y=X[0],Y[0];f=0 if j not in X else (1 if X[j]==0 else 2);g=0 if i not in Y else (1 if Y[i]==0 else 2)
   S=(X.keys()&Y.keys())-{i,j};V=clean_edges[(f,g,len(S),sum(X[h]==Y[h] for h in S))]
  if not V:return False
  C[i,j]=V;C[j,i]={(b,a) for a,b in V}
 domains={i:set.intersection(*[{a for a,b in C[i,j]} for j in leaves if j!=i]) for i in leaves}
 def rec(U,A):
  if not U:return True
  i=min(U,key=lambda i:len(domains[i]))
  for a in domains[i]:
   if all((a,b) in C[i,j] for j,b in A.items()):
    A[i]=a
    if rec(U-{i},A):return True
    del A[i]
  return False
 return rec(set(leaves),{})
res=[];hist=Counter()
for ex,A in G:
 for H in marks(ex,A):
  if not known_ok(H,A):continue
  opts=[]
  for i,(t,m) in enumerate(A):
   if m.bit_count()!=3:continue
   rows=[{k:v for k,v in H[h].items() if k!=i} for h in range(5) if m>>h&1]
   assert all(len(r)==2 for r in rows)
   if len(set().union(*(r.keys() for r in rows)))>5:continue
   z=shape(rows);hist[z]+=1;opts.append((i,z))
  assert opts,'no overlapping q3 section'
  res.append((ex,A,H,opts))
print('literal known-compatible assignments',len(res),'required shapes',len(hist))
for s,n in sorted(hist.items()):print('shape',s,n)
json.dump(res,open(sys.argv[4],'w'))
