# Exact verification of bounded nondeterministic digit invariants.
# Determinize each candidate on reachable subsets, then use the
# same carry-state reachability checker as the DFA synthesis.
import sys,time,itertools,json
from collections import deque
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from automatic_cegis import bits,step,verify,bfs

def determinize(T,F):
 S=[1];index={1:0};D=[];A=[]
 for mask in S:
  A.append(any(F[i] and mask>>i&1 for i in range(len(T))))
  row=[]
  for s in range(4):
   v=0
   for i in range(len(T)):
    if mask>>i&1:v|=T[i][s]
   if v not in index:index[v]=len(S);S.append(v)
   row.append(index[v])
  D.append(row)
 return D,A

def verify_nfa(T,F):
 D,A=determinize(T,F)
 pad=bfs(0,lambda q:[(D[q][s],s) for s in range(4)],lambda q:A[q]!=A[D[q][0]])
 if pad is not None:return ('eq',tuple(pad),tuple(pad)+(0,)),len(D)
 return verify(D,A),len(D)
class NFA:
 def __init__(self,n):
  self.n=n;self.ids=IDPool();self.S=Cadical195();self.trie={};self.L={};self.constraints=set()
  self.T=[[[self.ids.id(('T',i,a,j)) for j in range(n)] for a in range(4)] for i in range(n)]
  self.F=[self.ids.id(('F',i)) for i in range(n)]
  flat=[self.T[i][a] for i in range(n) for a in range(4)]
  for pos,row in enumerate(flat):
   for j in range(2,n):
    self.S.add_clause([-row[j]]+[flat[k][j-1] for k in range(pos+1)])
  self.node(())
 def andvar(self,a,b):
  z=self.ids.id()
  self.S.add_clause([-z,a]);self.S.add_clause([-z,b]);self.S.add_clause([z,-a,-b]);return z
 def or_eq(self,z,arr):
  self.S.add_clause([-z]+arr)
  for a in arr:self.S.add_clause([-a,z])
 def node(self,w):
  if w in self.trie:return self.trie[w]
  z=[self.ids.id(('R',w,i)) for i in range(self.n)]
  self.trie[w]=z
  if not w:
   for i,a in enumerate(z):self.S.add_clause([a if i==0 else -a])
  else:
   p=self.node(w[:-1]);a=w[-1]
   for j in range(self.n):
    self.or_eq(z[j],[self.andvar(p[i],self.T[i][a][j]) for i in range(self.n)])
  return z
 def label(self,w):
  if w not in self.L:
   p=self.node(w);z=self.ids.id(('L',w));self.L[w]=z
   self.or_eq(z,[self.andvar(p[i],self.F[i]) for i in range(self.n)])
  return self.L[w]
 def add(self,ex):
  if ex in self.constraints:return
  self.constraints.add(ex)
  a=self.label(ex[1])
  if ex[0]=='pos':self.S.add_clause([a])
  elif ex[0]=='neg':self.S.add_clause([-a])
  else:
   b=self.label(ex[2]);self.S.add_clause([-a,b])
   if ex[0]=='eq':self.S.add_clause([a,-b])
 def model(self):
  self.S.conf_budget(200000)
  r=self.S.solve_limited()
  if r is not True:return r,None,None
  M=set(x for x in self.S.get_model() if x>0)
  T=[[sum(1<<j for j,z in enumerate(self.T[i][a]) if z in M) for a in range(4)] for i in range(self.n)]
  F=[z in M for z in self.F]
  return True,T,F

def run(n,prior,secs):
 t=time.perf_counter();s=NFA(n)
 for ex in sorted(prior):s.add(ex)
 num=0
 while time.perf_counter()-t<secs and num<1000:
  ok,T,F=s.model()
  if ok is not True:
   print(n,'UNSAT' if ok is False else 'budget',num,'counterexamples',time.perf_counter()-t,flush=True);break
  ce,m=verify_nfa(T,F)
  if ce is None:
   print('VERIFIED NFA',n,T,F,'determinized',m,flush=True);break
  assert ce not in s.constraints
  s.add(ce);num+=1
  if num%25==0:print(n,'round',num,'prefixes',len(s.trie),'determinized',m,'seconds',time.perf_counter()-t,flush=True)
 else:print(n,'CAP',num,time.perf_counter()-t,flush=True)
 ret=list(s.constraints);s.S.delete();return ret
if __name__=='__main__':
 data=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'pebble-12-map/automatic_constraints.json'))
 prior=[tuple([a[0]]+[tuple(w) for w in a[1:]]) for a in data]
 for n in range(3,7):
  prior=run(n,prior,15)
 with open('pebble-12-map/nfa_constraints.json','w') as f:json.dump(prior,f)
