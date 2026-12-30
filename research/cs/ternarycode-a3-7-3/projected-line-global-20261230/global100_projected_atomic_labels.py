"""Exact redundant transformed hidden-pair channel for projected SAT.
For occupied prefix u, atom Z[u,s,t] iff hidden labels (a,b) have
s=a+b,t=a-b (mod3). Use Z to make visible distance-two collisions
binary clauses instead of four-literal trit conflicts. Channel enforces
same underlying original pair. Supports optional line-color variables
already defined by global100_line_intersection_parity.py: line
type linked to any adjacent pair's actual transformed labels if full.
Derived constraints hold for every original code.
"""
import sys,json,itertools as I
from global100_line_intersection_parity import lines,F
P=list(I.product(range(3),repeat=2));m=json.load(open(sys.argv[1]));n=int(sys.argv[2]);X=m['X'];Y=m['Y'];line_start=int(sys.argv[3]);out=sys.argv[4];q=[]
Z=[]
for u in range(243):
 A=[]
 for s,t in P:
  n+=1;A.append(n)
  a=2*(s+t)%3;b=2*(s-t)%3;v,w=Y[u][0][a],Y[u][1][b]
  q.extend([[-n,v],[-n,w],[n,-v,-w]])
 Z.append(A);q.append([-X[u],*A])
for u,v in I.combinations(range(243),2):
 d=sum(a!=b for a,b in zip(F[u],F[v]))
 if d==2:
  for i in range(9):q.append([-Z[u][i],-Z[v][i]])
L,D=lines()
for k,vs in enumerate(L):
 a,b,c=vs;h=line_start+k+1
 # type true iff s changes on the line (same t). Pair a,b suffices.
 for i,j in I.product(range(9),repeat=2):
  s,t=P[i];s2,t2=P[j]
  if (s!=s2)+(t!=t2)!=1:continue
  q.append([-X[c],-Z[a][i],-Z[b][j],h if s!=s2 else -h])
with open(out,'w') as f:
 print('p cnf',n,len(q),file=f)
 for c in q:print(*c,0,file=f)
json.dump({'Z':Z,'nv':n,'nc':len(q)},open(out+'.map','w'))
print('atomic transformed labels',len(Z)*9,'new clauses',len(q),'vars',n)
