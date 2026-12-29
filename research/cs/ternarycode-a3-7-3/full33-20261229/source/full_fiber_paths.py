"""If full-fiber paths have length divisible by 3, equal line endpoints require tail distance >=3."""
from itertools import product,combinations
from pathlib import Path
import json,sys
T=list(product(range(3),repeat=4))
D=[[sum(x!=y for x,y in zip(a,b)) for b in T] for a in T]
N=[{j for j in range(81) if D[i][j]==1} for i in range(81)]
Q=set()
for a in range(81):
 for b in N[a]:
  for c in N[b]-{a}:
   for d in N[c]-{a,b}:
    # full triangles are allowed, but any extra chord causing degree 3 is already forbidden.
    if D[a][d]<=2:
     Q.add(tuple(sorted((a,b,c,d))))
# Independent exhaustive test of P4 local line compatibility, normalized first full line.
P=list(product(range(3),repeat=3))
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
L=[tuple(sorted(q)) for q in combinations(P,3) if all(hd(a,b)==3 for a,b in combinations(q,2))]
assert len(L)==36
A=[[all(hd(a,b)>=2 for a in l for b in k) for k in L] for l in L]
B=[[not(set(l)&set(k)) for k in L] for l in L]
# For full paths, not all assignments are forced periodic: nonbacktracking in line labels requires
# the endpoints at any two consecutive edges are distinct (tail distance <=2).
for i in range(36):
 for j in range(36):
  if not A[i][j]:continue
  for k in range(36):
   if not(A[j][k] and B[i][k]):continue
   for l in range(36):
    if A[k][l] and B[j][l]:
     assert i==l,(i,j,k,l)
print("full-line families",len(L),"forbidden path support sets",len(Q))
# Count new exact cuts beyond rectangle and degree>=3 clauses.
def already(q):
 return any(len(N[i]&set(q))>=3 for i in q) or all(len(N[i]&set(q))==2 for i in q)
R=sorted(q for q in Q if not already(q))
print("new path cuts",len(R))
if len(sys.argv)>1:
 f=Path(sys.argv[1]);s=f.read_text().splitlines();h=s[0].split();Z=json.load(open(str(f).replace('-star-master.cnf','-map.json')))['Z'];z=lambda i:Z[i][2]
 h[3]=str(int(h[3])+len(R))
 out=f.with_name(f.name.replace('-star-master','-path-star-master'))
 out.write_text(' '.join(h)+'\n'+'\n'.join(s[1:]+[' '.join(str(-z(i)) for i in q)+' 0' for q in R])+'\n')
 print(out)
json.dump(R,open('/tmp/a373-full-path-cuts.json','w'))
