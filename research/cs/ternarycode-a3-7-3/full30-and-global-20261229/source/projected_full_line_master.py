"""Global compact full-line relation model on punctured five-trit occupancy.
Full coordinate line has two erased symbols a,b satisfying b=s*a+c (s=+-1).
Intersecting full lines have opposite s. Along one line, distinct intersections
force distinct c on its neighbors. Parallel full lines distance1 have equal s.
All clauses are nonrestrictive when protected line is not full.
"""
from itertools import product,combinations
from pathlib import Path
import json,sys,time
F=list(product(range(3),repeat=5));ix={w:i for i,w in enumerate(F)}
L=[];axes=[];base=[]
for j in range(5):
 for a in product(range(3),repeat=4):
  q=tuple(ix[a[:j]+(v,)+a[j:]] for v in range(3));L.append(q);axes.append(j);base.append(a)
assert len(L)==405
N=[[] for i in F]
for k,q in enumerate(L):
 for i in q:N[i].append(k)
assert all(len(a)==5 for a in N)
class Add:
 def __init__(self,n):self.n=n;self.C=[]
 def var(self):self.n+=1;return self.n
 def add(self,*a):self.C.append(a)
 def count(self,q,lim): # encode at most using one-direction sequential threshold
  A=[self.var() for _ in range(lim+1)];self.add(-A[lim])
  # incremental threshold recurrence: positive input forces threshold state
  prev=None
  for v in q:
   row=[self.var() for _ in range(lim+1)]
   self.add(-v,row[0])
   if prev:
    for j in range(lim+1):self.add(-prev[j],row[j])
    for j in range(1,lim+1):self.add(-prev[j-1],-v,row[j])
   prev=row
  self.add(-prev[lim])
def add_model(path):
 f=Path(path);ss=f.read_text().splitlines();head=ss[0].split();C=Add(int(head[2]));A=[i+2 for i in range(243)]
 Z=[C.var() for _ in L];S=[C.var() for _ in L];I=[[C.var() for _ in range(3)] for _ in L]
 for k,q in enumerate(L):
  for i in q:C.add(-Z[k],A[i])
  C.add(Z[k],*[-A[i] for i in q]);C.add(-Z[k],*I[k])
  for a,b in combinations(I[k],2):C.add(-a,-b)
 pairs=set()
 for a in N:
  for l,m in combinations(a,2):pairs.add((l,m))
 for l,m in pairs:
  C.add(-Z[l],-Z[m],S[l],S[m]);C.add(-Z[l],-Z[m],-S[l],-S[m])
 for l,q in enumerate(L):
  for a,b in combinations(q,2):
   for m in N[a]:
    if m==l:continue
    for n in N[b]:
     if n==l:continue
     for c in range(3):C.add(-Z[l],-Z[m],-Z[n],-I[m][c],-I[n][c])
 par=0
 for l,m in combinations(range(len(L)),2):
  if axes[l]==axes[m] and sum(a!=b for a,b in zip(base[l],base[m]))==1:
   C.add(-Z[l],-Z[m],-S[l],S[m]);C.add(-Z[l],-Z[m],S[l],-S[m]);par+=1
 for j in range(5):C.count([Z[k] for k in range(len(L)) if axes[k]==j],30)
 C.count(Z,66)
 out=f.with_name(f.name.replace('-master','-line-master'));out.write_text(f'p cnf {C.n} {int(head[3])+len(C.C)}\n'+'\n'.join(ss[1:]+[' '.join(map(str,q))+' 0' for q in C.C])+'\n')
 print('full lines',len(L),'cross pairs',len(pairs),'parallel pairs',par,'new vars',C.n-int(head[2]),'new clauses',len(C.C),'output',out,flush=True)
if __name__=='__main__':add_model(sys.argv[1])
