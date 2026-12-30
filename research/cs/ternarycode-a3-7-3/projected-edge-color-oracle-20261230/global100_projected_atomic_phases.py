"""Extend near-code phase hints to transformed label atoms; no assumptions."""
import sys,json
D=json.load(open(sys.argv[1]));Z=json.load(open(sys.argv[2]))['Z'];X=D['X'];Y=D['Y']
with open(sys.argv[4],'w') as out:
 for line in open(sys.argv[3]):
  n,*L=map(int,line.split());assert n==len(L)
  P=set(x for x in L if x>0);new=[]
  for i,x in enumerate(X):
   if x in P:
    a,b=[next(k for k,v in enumerate(row) if v in P) for row in Y[i]]
    z=3*((a+b)%3)+(a-b)%3
   else:z=-1
   new.extend(v if j==z else -v for j,v in enumerate(Z[i]))
  print(len(L)+len(new),*L,*new,file=out)
