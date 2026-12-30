"""Verify 4D fiber realization of a 5-projection occupancy assignment.
A failed exact cover yields a necessary guarded clause. Unknown never cuts.
"""
import sys,json,itertools as I
from functools import lru_cache
M=json.load(open(sys.argv[1]));O={(tuple(T),tuple(y)):u for T,y,u in M['occ']}
model={}
for line in open(sys.argv[2]):
 if line.startswith('v '):
  for s in map(int,line.split()[1:]):
   if s:model[abs(s)]=s>0
if not model:raise ValueError('No DIMACS v assignment')
def truth(x):return model[abs(x)]==(x>0)
P=list(I.product(range(3),repeat=4));J=list(I.combinations(range(4),2))
W=[sum(1<<(9*k+3*w[i]+w[j]) for k,(i,j) in enumerate(J)) for w in P]
A=[sum(1<<j for j,y in enumerate(P) if sum(a!=b for a,b in zip(x,y))>=3) for x in P]
B=[sum(1<<j for j,m in enumerate(W) if m>>i&1) for i in range(54)]
ALL=(1<<54)-1
def solve(t,Y,N,limit=100000):
 cand=sum(1<<i for i,w in enumerate(W) if not w&N);nodes=0
 @lru_cache(None)
 def dfs(k,R,C):
  nonlocal nodes
  nodes+=1
  if nodes>limit:return None
  if k==0:return R==0
  if C.bit_count()<k or R.bit_count()>6*k:return False
  if R:
   q=R;best=None
   while q:
    b=q&-q;q-=b;v=C&B[b.bit_length()-1]
    if not v:return False
    if best is None or v.bit_count()<best.bit_count():best=v
   L=best;unknown=False
   while L:
    b=L&-L;L-=b;i=b.bit_length()-1
    z=dfs(k-1,R&~W[i],C&A[i])
    if z is True:return True
    if z is None:unknown=True
   return None if unknown else False
  unknown=False
  while C.bit_count()>=k:
   b=C&-C;C-=b;i=b.bit_length()-1
   z=dfs(k-1,0,C&A[i])
   if z is True:return True
   if z is None:unknown=True
  return None if unknown else False
 return dfs(t,Y,cand)
cut=[];checked=0;unknown=0;maxcuts=int(sys.argv[4]) if len(sys.argv)>4 else 32
for T in I.combinations(range(7),3):
 F=[i for i in range(7) if i not in T]
 for y in I.product(range(3),repeat=3):
  u=O[T,y];v=[truth(x) for x in u];assert v==sorted(v,reverse=True);t=sum(v);assert 0<=t<=8
  lits=[]
  for i,j in J:
   SS=tuple(sorted(T+(F[i],F[j])))
   for a,b in I.product(range(3),repeat=2):
    z=dict(zip(T,y));z[F[i]]=a;z[F[j]]=b
    lits.append(O[SS,tuple(z[x] for x in SS)][0])
  Y=sum(1<<i for i,x in enumerate(lits) if truth(x));N=ALL^Y
  checked+=1;z=solve(t,Y,N)
  if z is None:unknown+=1;continue
  if z:continue
  for i in range(54):
   b=1<<i;YY=Y&~b;NN=N&~b
   if solve(t,YY,NN) is False:Y,N=YY,NN
  assert solve(t,Y,N) is False
  clause=([-u[t-1]] if t else [])+[u[t]]
  clause += [-lits[i] for i in range(54) if Y>>i&1]
  clause += [lits[i] for i in range(54) if N>>i&1]
  assert all(not truth(x) for x in clause)
  cut.append(dict(T=T,y=y,t=t,yes=Y,no=N,clause=clause));print('incompatible fiber',T,y,t,'core',Y.bit_count()+N.bit_count(),flush=True)
  if len(cut)>=maxcuts:break
 if len(cut)>=maxcuts:break
json.dump(dict(checked=checked,unknown=unknown,cuts=cut),open(sys.argv[3],'w'),indent=1)
print('checked',checked,'unknown',unknown,'cuts',len(cut))
