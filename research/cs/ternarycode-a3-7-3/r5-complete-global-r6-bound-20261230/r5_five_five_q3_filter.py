"""Exact R5 five-five type CSP on known q1, q2, and selected q3 marks.
The four selected marker shape orbits cover >=2 distinct q3 axes
in EVERY literal known-compatible assignment."""
import sys,itertools,json
from collections import defaultdict,Counter
S={(0,0,0,0,1,30,36),(0,0,0,0,6,26,35),(0,0,0,1,5,25,31),(0,0,0,1,5,26,30)}
D=json.load(open(sys.argv[1]));E=defaultdict(set)
def kind(a):return 1 if a<92 else 2 if a<1944 else 3
for p in sys.argv[2:5]:
 for l in open(p):
  if l.startswith('edge '):
   a,b,*z,n=map(int,l.split()[1:]);assert len(z)==7;E[kind(a),kind(b),tuple(z)].add((a,b))
def canoncol(vals):
 d={};s=0
 for x in vals:s=5*s+(0 if x is None else d.setdefault(x,len(d)+1))
 return s
def signature(A,B,i,j):
 best=None
 for x in itertools.permutations(A):
  for y in itertools.permutations(B):
   rows=x+y;col=[canoncol([r.get(h) for r in rows]) for h in range(7)]
   z=tuple([col[i],col[j]]+sorted(col[h] for h in range(7) if h not in (i,j)))
   if best is None or z<best:best=z
 return best
sur=[];pairbad=cliquebad=0;cover=Counter()
for ex,A,H,opts in D:
 H=[{int(i):v for i,v in r.items()} for r in H]
 chosen={i for i,s in opts if tuple(s) in S}
 assert len(chosen)>=2
 cover[len(chosen)]+=1
 K=[i for i,(t,m) in enumerate(A) if m.bit_count()<=2 or i in chosen]
 owner={i:[h for h in range(5) if A[i][1]>>h&1] for i in K};R={i:[H[h] for h in owner[i]] for i in K}
 C={}
 for i,j in itertools.combinations(K,2):
  X,Y=R[i],R[j];V=E[len(X),len(Y),signature(X,Y,i,j)]
  if not V:break
  C[i,j]=V;C[j,i]={(b,a) for a,b in V}
 else:
  domains={i:set.intersection(*[{a for a,b in C[i,j]} for j in K if j!=i]) for i in K}
  def rec(U,A):
   if not U:return True
   i=min(U,key=lambda i:len(domains[i]))
   for a in domains[i]:
    if all((a,b) in C[i,j] for j,b in A.items()):
     A[i]=a
     if rec(U-{i},A):return True
     del A[i]
   return False
  if rec(set(K),{}):sur.append((ex,A,H,opts))
  else:cliquebad+=1
  continue
 pairbad+=1
print('COMPLETE' if '--complete' in sys.argv else 'PARTIAL CATALOG ONLY','assignments',len(D),'survivors',len(sur),'pair rejects',pairbad,'clique rejects',cliquebad,'q3 axes chosen',cover)
json.dump(sur,open(sys.argv[5],'w'))
