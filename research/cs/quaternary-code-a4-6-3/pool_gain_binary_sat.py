"""Exact gain model on candidate pool with binary-adder cardinality comparator.
Use candidate variables and removed incumbent variables. This avoids a huge
'choose >=M+1 of all vertices' sequential counter.
"""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
import sys,time
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
lines=Path(sys.argv[1]).read_text().splitlines();n,d,M,K=map(int,lines[0].split());base=list(map(int,lines[1].split()));P=[list(map(int,l.split()))for l in lines[2:]]
maxR=int(sys.argv[2]);budget=int(sys.argv[3]);N=len(P);W=[z[0]for z in P];assert len(set(W))==N
class CNF:
 def __init__(self,n):self.v=n;self.E=[];self.zero=self.new();self.E.append([-self.zero])
 def new(self):self.v+=1;return self.v
 def add(self,*a):self.E.append(list(a))
 def xx(self,a,b):
  if a==self.zero:return b
  if b==self.zero:return a
  z=self.new();self.add(-a,-b,-z);self.add(a,b,-z);self.add(a,-b,z);self.add(-a,b,z);return z
 def AND(self,a,b):
  if a==self.zero or b==self.zero:return self.zero
  z=self.new();self.add(-z,a);self.add(-z,b);self.add(-a,-b,z);return z
 def OR(self,a,b):return -self.AND(-a,-b)
 def maj(self,a,b,c):
  if c==self.zero:return self.AND(a,b)
  z=self.new();self.add(-a,-b,z);self.add(-a,-c,z);self.add(-b,-c,z);self.add(a,b,-z);self.add(a,c,-z);self.add(b,c,-z);return z
 def sum2(self,a,b):
  c=self.zero;S=[]
  for i in range(max(len(a),len(b))):
   p=a[i]if i<len(a)else self.zero;q=b[i]if i<len(b)else self.zero
   S.append(self.xx(self.xx(p,q),c));c=self.maj(p,q,c)
  S.append(c);return S
 def count(self,V):
  if not V:return [self.zero]
  Q=[[x]for x in V]
  while len(Q)>1:
   Q=[self.sum2(Q[i],Q[i+1])if i+1<len(Q)else Q[i]for i in range(0,len(Q),2)]
  return Q[0]
 def gt(self,A,B):
  eq=-self.zero;gt=self.zero
  for i in reversed(range(max(len(A),len(B)))):
   a=A[i]if i<len(A)else self.zero;b=B[i]if i<len(B)else self.zero
   gt=self.OR(gt,self.AND(eq,self.AND(a,-b)));eq=self.AND(eq,-self.xx(a,b))
  return gt
f=CNF(N+M)
# y variables removed incumbent; x selected candidate.
for i,z in enumerate(P,1):
 for j in z[1:]:f.add(-i,N+j+1)
R=defaultdict(list)
for i,w in enumerate(W,1):
 for T in combinations(range(n),n-d+1):
  p=sum((w>>(2*j)&3)<<(2*k)for k,j in enumerate(T));R[T,p].append(i)
for Q in R.values():
 if len(Q)<2:continue
 if len(Q)<=6:f.E.extend([-a,-b]for a,b in combinations(Q,2))
 else:
  t=CardEnc.atmost(Q,1,top_id=f.v,encoding=EncType.seqcounter);f.v=t.nv;f.E+=t.clauses
x=list(range(1,N+1));y=list(range(N+1,N+M+1));f.add(f.gt(f.count(x),f.count(y)))
if maxR<M:
 t=CardEnc.atmost(y,maxR,top_id=f.v,encoding=EncType.seqcounter);f.v=t.nv;f.E+=t.clauses
if (n,d,M)==(8,5,76):
 t=CardEnc.atleast(y,13,top_id=f.v,encoding=EncType.seqcounter);f.v=t.nv;f.E+=t.clauses
if len(sys.argv)>4:
 G=[list(map(int,l.split()))for l in Path(sys.argv[4]).read_text().splitlines()[1:]]
 reps=sorted({min(g[i]for g in G)for i in range(M)});f.E.append([N+r+1 for r in reps])
print('candidate pool',N,'incumbent',M,'max remove',maxR,'vars',f.v,'clauses',len(f.E),flush=True)
t=time.monotonic()
with Solver(name='cadical195',bootstrap_with=f.E)as s:
 s.set_phases([-i for i in x+y])
 for b in [min(budget,20000),budget]:
  s.conf_budget(b);yes=s.solve_limited(expect_interrupt=True)
  print('budget',b,'SAT',yes,'seconds',time.monotonic()-t,flush=True)
  if yes:
   S=set(s.get_model());Z=[w for j,w in enumerate(base)if N+j+1 not in S]+[w for i,w in enumerate(W,1)if i in S]
   def dist(a,b):x=a^b;return ((x|(x>>1))&0x5555).bit_count()
   assert len(Z)>=M+1 and len(Z)==len(set(Z)) and all(dist(a,b)>=d for a,b in combinations(Z,2))
   Path(f'answer-{n}-{d}-pool-binary.txt').write_text('\n'.join(''.join(str(w>>(2*i)&3)for i in range(n))for w in Z)+'\n');print('FOUND',len(Z),flush=True);break
  if yes is False:break
