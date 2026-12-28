# Bounded DFA invariant synthesis with exact LSB-first arithmetic verifier.
# This is not a claim about larger automata; accepts only verified candidates.
import sys,time,itertools,json
from collections import deque
from pysat.solvers import Cadical195
from pysat.formula import IDPool

def bits(u,v):
 w=[]
 while u or v:
  w.append((u&1)|((v&1)<<1));u>>=1;v>>=1
 return tuple(w)
def val(w):
 return (sum((x&1)<<i for i,x in enumerate(w)),sum(((x>>1)&1)<<i for i,x in enumerate(w)))
def step(x):
 u,v=x
 if u<v:return 4*u-1,v-u
 if u>v+1:return u-v,4*v+1

def bfs(seed,nextfn,bad):
 Q=deque([seed]);P={seed:None}
 while Q:
  s=Q.popleft()
  if bad(s):
   w=[]
   while P[s] is not None:
    s,a=P[s];w.append(a)
   return w[::-1]
  for t,a in nextfn(s):
   if t not in P:P[t]=(s,a);Q.append(t)
 return None

def verify(T,F):
 # Reach accepted zero-coordinate words.
 w=bfs((0,False,False),lambda s:[((T[s[0]][x],s[1] or bool(x&1),s[2] or bool(x&2)),x) for x in range(4)],lambda s:F[s[0]] and not(s[1] and s[2]))
 if w is not None:return ('neg',tuple(w))
 # Reach accepted stop words via linear carry u-v-epsilon=0.
 for e in (0,1):
  def nx(s):
   q,c=s
   for x in range(4):
    d=c+(x&1)-((x>>1)&1)
    if d%2==0:yield (T[q][x],d//2),x
  w=bfs((0,-e),nx,lambda s:F[s[0]] and s[1]==0)
  if w is not None:return ('neg',tuple(w))
 # Closure against exact synchronous transition relations.
 for branch in ('A','B'):
  def nx(s):
   a,b,c,d,seen,X,Y=s
   for x in range(16):
    ui=x&1;vi=(x>>1)&1;uo=(x>>2)&1;vo=(x>>3)&1
    if branch=='A':
     C=c+uo-4*ui;D=d+vo-vi+ui
    else:
     C=c+uo-ui+vi;D=d+vo-4*vi
    if (C|D)&1:continue
    pos=branch=='A' or seen
    yield (T[a][x&3],T[b][x>>2],C//2,D//2,True,X or (pos and bool(uo)),Y or (pos and bool(vo))),x
  seed=(0,0,1 if branch=='A' else 0,0 if branch=='A' else -1,False,False,False)
  w=bfs(seed,nx,lambda s:F[s[0]] and not F[s[1]] and s[2]==s[3]==0 and s[5] and s[6])
  if w is not None:
   a=tuple(x&3 for x in w);b=tuple(x>>2 for x in w)
   assert step(val(a))==val(b),(branch,val(a),val(b))
   return ('imp',a,b)
 return None

class Synth:
 def __init__(self,n,sym=True,msb=False):
  self.n=n;self.msb=msb;self.ids=IDPool();self.S=Cadical195();self.trie={};self.labels={};self.constraints=set()
  self.T=[[[self.ids.id(('T',i,a,j)) for j in range(n)] for a in range(4)] for i in range(n)]
  self.F=[self.ids.id(('F',i)) for i in range(n)]
  for i in range(n):
   for a in range(4):
    self.one(self.T[i][a])
   if not msb:
    for j,t in enumerate(self.T[i][0]):
     self.S.add_clause([-t,-self.F[i],self.F[j]]);self.S.add_clause([-t,self.F[i],-self.F[j]])
  if msb:self.S.add_clause([self.T[0][0][0]])
  if sym:
   # Canonical discovery order, valid also when padding with unreachable states.
   flat=[self.T[i][a] for i in range(n) for a in range(4)]
   for pos,row in enumerate(flat):
    for j in range(2,n):
     self.S.add_clause([-row[j]]+[flat[k][j-1] for k in range(pos)])
  self.node(())
 def one(self,L):
  self.S.add_clause(L)
  for a,b in itertools.combinations(L,2):self.S.add_clause([-a,-b])
 def node(self,w):
  if w in self.trie:return self.trie[w]
  if not w:self.trie[w]=[self.ids.id(('Q',w,i)) for i in range(self.n)];self.S.add_clause([self.trie[w][0]]);self.one(self.trie[w]);return self.trie[w]
  p=self.node(w[:-1]);s=w[-1]
  z=[self.ids.id(('Q',w,i)) for i in range(self.n)];self.trie[w]=z;self.one(z)
  for i in range(self.n):
   for j in range(self.n):self.S.add_clause([-p[i],-self.T[i][s][j],z[j]])
  return z
 def label(self,w):
  w=tuple(w)
  # Padding equivalence, normalize trailing 00.
  while w and w[-1]==0:w=w[:-1]
  if self.msb:w=w[::-1]
  if w not in self.labels:
   q=self.node(w);L=self.ids.id(('L',w));self.labels[w]=L
   for i in range(self.n):
    self.S.add_clause([-q[i],-L,self.F[i]]);self.S.add_clause([-q[i],L,-self.F[i]])
  return self.labels[w]
 def add(self,ex):
  if ex in self.constraints:raise RuntimeError(('duplicate counterexample',ex))
  self.constraints.add(ex)
  if ex[0]=='pos':self.S.add_clause([self.label(ex[1])])
  elif ex[0]=='neg':self.S.add_clause([-self.label(ex[1])])
  else:self.S.add_clause([-self.label(ex[1]),self.label(ex[2])])
 def model(self):
  self.S.conf_budget(200000)
  r=self.S.solve_limited()
  if r is not True:return r,None,None
  M=set(x for x in self.S.get_model() if x>0)
  T=[[next(j for j,z in enumerate(self.T[i][a]) if z in M) for a in range(4)] for i in range(self.n)]
  F=[z in M for z in self.F]
  return True,T,F
 def close(self):self.S.delete()

def run(n,secs,prior=(),sym=True):
 t=time.perf_counter();s=Synth(n,sym);x=(3,1)
 for i in range(16):s.add(('pos',bits(*x)));x=step(x)
 for k in range(1,12):
  for x in [(k,k),(k+1,k),(k,0),(0,k)]:s.add(('neg',bits(*x)))
 for ex in prior:
  if ex not in s.constraints:s.add(ex)
 exN=0
 while time.perf_counter()-t<secs and exN<2000:
  ok,T,F=s.model()
  if ok is not True:
   print(n,'UNSAT' if ok is False else 'solver budget',exN,'counterexamples',time.perf_counter()-t,flush=True);ret=list(s.constraints);s.close();return ret,ok
  ce=verify(T,F)
  if ce is None:
   print('VERIFIED DFA',n,T,F,flush=True);ret=list(s.constraints);s.close();return ret,True
  s.add(ce);exN+=1
  if exN%50==0:print(n,'round',exN,'prefixes',len(s.trie),'seconds',time.perf_counter()-t,flush=True)
 print(n,'capped',exN,'seconds',time.perf_counter()-t,flush=True);ret=list(s.constraints);s.close();return ret,None
if __name__=='__main__':
 prior=[]
 for n in map(int,sys.argv[1:] or range(2,11)):
  prior,result=run(n,15,sorted(prior),True)
  with open('pebble-12-map/automatic_constraints.json','w') as f:json.dump(prior,f)

