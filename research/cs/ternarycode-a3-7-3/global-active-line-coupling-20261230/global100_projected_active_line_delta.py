"""Exact redundant projected line types for ALL occupied visible D1 edges.
Uses transformed label channel. Every line with >=2 occupied points
has one type; third point, if present, necessarily same type. Local
degree-color cap2 and alternating square constraints strengthen SAT
propagation. All clauses follow from original pairwise distance.
"""
import itertools as I,json,sys
from global100_line_intersection_parity import F,ix,lines
L,D=lines();M=json.load(open(sys.argv[1]));Z=json.load(open(sys.argv[2]))['Z'];X=M['X'];start=int(sys.argv[3]);nv=int(sys.argv[4]);P=list(I.product(range(3),repeat=2));C=[]
for l,vs in enumerate(L):
 h=start+l+1
 for a,b in I.combinations(vs,2):
  for i,j in I.product(range(9),repeat=2):
   s,t=P[i];u,v=P[j]
   if (s!=u)+(t!=v)==1:C.append([-Z[a][i],-Z[b][j],h if s!=u else -h])
links=len(C)
for x in range(243):
 hs=[start+D[x,j]+1 for j in range(5)]
 A=[tuple(y for y in L[D[x,j]] if y!=x) for j in range(5)]
 for j,k in I.combinations(range(5),2):
  a,b=hs[j],hs[k]
  for p,q in ((j,k),(k,j)):
   for y in A[q]:
    g=[-X[x],*[-X[w] for w in A[p]],-X[y]]
    C.extend([g+[a,b],g+[-a,-b]])
 for j,k,l in I.combinations(range(5),3):
  a,b,c=hs[j],hs[k],hs[l]
  for v in I.product(A[j],A[k],A[l]):
   g=[-X[x],*[-X[w] for w in v]];C.extend([g+[a,b,c],g+[-a,-b,-c]])
local=len(C)-links
for i,j in I.combinations(range(5),2):
 for w in F:
  for a,b in I.product(range(3),repeat=2):
   if not(a<w[i] and b<w[j]):continue
   x=list(w);x[i]=a;y=list(w);y[j]=b;z=list(x);z[j]=b
   u,v,s,t=map(ix.__getitem__,(w,tuple(z),tuple(x),tuple(y)));g=[-X[r] for r in (u,v,s,t)]
   h=start+D[u,i]+1;f=start+D[u,j]+1;h2=start+D[v,i]+1;f2=start+D[v,j]+1
   C.extend([g+[h,f],g+[-h,-f],g+[-h,h2],g+[h,-h2],g+[-f,f2],g+[f,-f2]])
with open(sys.argv[5],'w') as f:
 print('p cnf',nv,len(C),file=f)
 for c in C:print(*c,0,file=f)
print('active lines projected links',links,'local',local,'squares',len(C)-links-local,'total',len(C))
