"""Necessary occupancy-only full-line intersection bipartiteness.
For each fixed 5-coordinate projection, assign a Boolean color to each
coordinate line. If the five distinct points of two intersecting lines
are occupied, the colors differ. Proof: map the two deleted trits
(a,b) to (a+b,a-b) mod3. Each D1 adjacency changes precisely one
new coordinate. Full coordinate lines map to one-axis triangles.
At the intersection of full lines the four visible neighbors have
pairwise visible distance <=2 and must all have distinct hidden pairs.
One axis supplies only two possible neighbors, so colors differ.
No claim about partial lines or lower-degree branches.
"""
import sys,json,itertools as I
F=list(I.product(range(3),repeat=5));ix={q:i for i,q in enumerate(F)}
def lines():
 L=[];D={}
 for j in range(5):
  for q in F:
   if q[j]:continue
   k=len(L);U=tuple(ix[q[:j]+(a,)+q[j+1:]] for a in range(3));L.append(U)
   for x in U:D[x,j]=k
 assert len(L)==405
 return L,D
def clauses(occupancies,start):
 L,D=lines();n=start
 for U in occupancies:
  Y=list(range(n+1,n+406));n+=405
  for x in range(243):
   for i,j in I.combinations(range(5),2):
    a,b=D[x,i],D[x,j];P=sorted(set(L[a])|set(L[b]));assert len(P)==5
    g=[-U[p] for p in P]
    yield g+[Y[a],Y[b]]
    yield g+[-Y[a],-Y[b]]
def generate(mode,m,base,out):
 if mode=='projected': B=[m['X']]
 elif mode=='full':
  O={(tuple(T),tuple(q)):u for T,q,u in m['occ']};B=[[O[T,q][0] for q in F] for T in I.combinations(range(7),5)]
 else:raise ValueError(mode)
 n=int(base);count=4860*len(B)
 with open(out,'w') as f:
  print('p cnf',n+405*len(B),count,file=f)
  for c in clauses(B,n):print(*c,0,file=f)
 print(mode,'new vars',405*len(B),'clauses',count)
if __name__=='__main__':generate(sys.argv[1],json.load(open(sys.argv[2])),sys.argv[3],sys.argv[4])
