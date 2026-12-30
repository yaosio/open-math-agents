"""Selected rooted projections' square-type propagation.
An occupied visible binary 2D face (square) has four distinct hidden
pairs because all visible pair distances <=2. In transformed labels
its four side edges form a simple 4-cycle of H(2,3), where opposite
edges share type and adjacent ones differ. (A 3-point line cannot
contain a simple 4-cycle, so every C4 alternates axes.) Guard by all
four occupancy bits; no assumption about which roots selected.
For efficiency choose only squares containing a projected anchor word.
"""
import sys,json,itertools as I
from global100_line_intersection_parity import F,ix,lines
L,D=lines();P=list(I.combinations(range(7),5));pidx={T:i for i,T in enumerate(P)}
M=json.load(open(sys.argv[1]));O={(tuple(T),tuple(q)):u[0] for T,q,u in M['occ'] if len(T)==5}
start=int(sys.argv[2]);roots=[(0,)*7,(0,0,0,0,1,1,1)]
if len(sys.argv)>4:
 A=json.load(open(sys.argv[4]))['reps'];roots=sorted(set(roots)|{tuple(w) for r in A for w in r[-1]})
squares=set()
for T in P:
 for x in roots:
  w=tuple(x[j] for j in T)
  for i,j in I.combinations(range(5),2):
   for a,b in I.product(range(3),repeat=2):
    if a==w[i] or b==w[j]:continue
    u=list(w);u[i]=a;v=list(w);v[j]=b;z=list(u);z[j]=b
    Q=tuple(sorted([ix[w],ix[tuple(u)],ix[tuple(v)],ix[tuple(z)]]));squares.add((T,Q))
C=[]
for T,Q in sorted(squares):
 u=Q[0];q=F[u];axes=[j for j in range(5) if len({F[x][j] for x in Q})==2];i,j=axes
 v=next(x for x in Q if F[x][i]!=q[i] and F[x][j]!=q[j])
 h=start+405*pidx[T]+D[u,i]+1;f=start+405*pidx[T]+D[u,j]+1
 h2=start+405*pidx[T]+D[v,i]+1;f2=start+405*pidx[T]+D[v,j]+1
 g=[-O[T,F[x]] for x in Q]
 C.extend([g+[h,f],g+[-h,-f],g+[-h,h2],g+[h,-h2],g+[-f,f2],g+[f,-f2]])
# Independent exact rook C4 classification
P2=list(I.product(range(3),repeat=2));n=0
for v in I.permutations(P2,4):
 es=[(v[i],v[(i+1)%4]) for i in range(4)]
 if any(sum(a!=b for a,b in zip(x,y))!=1 for x,y in es):continue
 t=[x[0]!=y[0] for x,y in es];assert t[0]!=t[1] and t[0]==t[2] and t[1]==t[3];n+=1
assert n==72
with open(sys.argv[3],'w') as f:
 print('p cnf',start+21*405,len(C),file=f)
 for c in C:print(*c,0,file=f)
print('selected anchor roots',len(roots),'distinct squares',len(squares),'clauses',len(C),'verified rook 4-cycles',n)
