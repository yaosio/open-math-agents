"""Exact bounded SAT/CEGIS synthesis for edge-labelled binary reachability games.

Each branching vertex chooses one of two actions. An edge can have arbitrary
reachability-target labels (replace it by a forced intermediate vertex in a
standard vertex-target arena). All vertices are reachable from start 0. For a
fixed profile, a loser certificate is a closed orbit overapprox avoiding its
target; a profitable deviation certificate is a length-N walk with a hit.
All other players' actions are fixed. These constraints are equivalent to
existence of a profitable deviation. The independent checker uses BFS.
"""
import sys,time,itertools,random,json
from pysat.formula import IDPool
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

class Synth:
 def __init__(self,n,k,edge_targets=True,all_profiles=False,fixed=None,cuts=False):
  self.n=n;self.k=k;self.edge_targets=edge_targets
  self.P=IDPool();self.s=Solver(name='cadical195');self.seen=set()
  self.clauses=0;self.added=0
  self.v=lambda *a:self.P.id(a)
  self.E=[[[self.v('E',v,e,w) for w in range(n)]for e in range(2)]for v in range(n)]
  self.O=[[self.v('O',v,p) for p in range(k)]for v in range(n)]
  self.T=[[[self.v('T',v,e,p)for p in range(k)]for e in range(2)]for v in range(n)]
  for v in range(n):
   self.one(self.O[v])
   for e in range(2):self.one(self.E[v][e])
   # action slots are unordered; duplicates permit forced vertices, and are
   # also used when representing a self-loop or a contraction.
   for a in range(n):
    for b in range(a):
     self.add([-self.E[v][0][a],-self.E[v][1][b]])
  self.add([self.O[0][0]])
  # Every player has a vertex; relabel by first appearance. Every nonroot
  # vertex has an incoming edge from an earlier vertex (a spanning-tree order).
  for p in range(k):
   self.add([self.O[v][p] for v in range(n)])
   if p:
    for v in range(n):self.add([-self.O[v][p]]+[self.O[u][p-1]for u in range(v)])
  for w in range(1,n):self.add([self.E[v][e][w]for v in range(w)for e in range(2)])
  for p in range(k):self.add([self.T[v][e][p]for v in range(n)for e in range(2)])
  if not edge_targets:
   # edge label is precisely target status of its destination; starting
   # vertex has no target for a player who can ever lose.
   self.VT=[[self.v('VT',w,p)for p in range(k)]for w in range(n)]
   for p in range(k):self.add([-self.VT[0][p]])
   for v,e,w,p in itertools.product(range(n),range(2),range(n),range(k)):
    self.add([-self.E[v][e][w],-self.VT[w][p],self.T[v][e][p]])
    self.add([-self.E[v][e][w],self.VT[w][p],-self.T[v][e][p]])
  if fixed:
   G,owners,targets=fixed
   for v in range(n):
    for e in range(2):self.add([self.E[v][e][G[v][e]]])
    self.add([self.O[v][owners[v]]])
    for e in range(2):
     for p in range(k):self.add([self.T[v][e][p] if targets[v][e]>>p&1 else -self.T[v][e][p]])
  if cuts:
   assert k==3
   self.coalition_cuts()
  if all_profiles:
   for ss in range(1<<n):self.profile(ss)
 def coalition_cuts(self):
  """Sound for three active players: none can force its own target (fix a
  forcing strategy and apply the two-player theorem); each complementary
  pair can force at least one of its targets, else the split safety
  strategies combine to a no-winner equilibrium. Board notes #3123761."""
  n,k=self.n,self.k;E,O,T=self.E,self.O,self.T
  V=self.v
  for p in range(k):
   D=[V('defend',p,v)for v in range(n)];self.add([D[0]])
   for v in range(n):
    G=[V('safeedge',p,v,e)for e in range(2)]
    self.add([-D[v]]+G)
    for e in range(2):
     self.add([-D[v],-O[v][p],G[e]])
     self.add([-G[e],-T[v][e][p]])
     for w in range(n):self.add([-G[e],-E[v][e][w],D[w]])
   # Complementary coalition can force union of targets: witness a finite
   # rank-decreasing attractor strategy (opponent is p).
   R=[[None]+[V('rank',p,v,r)for r in range(1,n+1)]for v in range(n)]
   W=[R[v][n]for v in range(n)];self.add([W[0]])
   for v in range(n):
    for r in range(1,n):self.add([-R[v][r],R[v][r+1]])
    good=[V('win_edge',p,v,e)for e in range(2)]
    self.add([-W[v]]+good)
    for e in range(2):
     self.add([-W[v],-O[v][p],good[e]])
     hit=V('win_hit',p,v,e);go=V('win_go',p,v,e)
     self.add([-good[e],hit,go]);self.add([-hit]+[T[v][e][q]for q in range(k)if q!=p])
     for w in range(n):
      self.add([-go,-E[v][e][w],-R[v][1]])
      for r in range(2,n+1):self.add([-go,-E[v][e][w],-R[v][r],R[w][r-1]])
 def add(self,c):
  self.s.add_clause(c);self.clauses+=1
 def one(self,vs):
  self.add(vs)
  for a,b in itertools.combinations(vs,2):self.add([-a,-b])
 def profile(self,z):
  if z in self.seen:return
  self.seen.add(z);n,k=self.n,self.k
  E,O,T=self.E,self.O,self.T
  b=lambda v:(z>>v)&1
  p=[self.v(z,'P',i)for i in range(k)];self.one(p)
  # Set closed under the chosen orbit, disjoint from winner-labelled edges.
  Y=[self.v(z,'safe',v)for v in range(n)]
  self.add([Y[0]])
  for v in range(n):
   for w in range(n):self.add([-Y[v],-E[v][b(v)][w],Y[w]])
   for i in range(k):self.add([-Y[v],-p[i],-T[v][b(v)][i]])
  # A walk of N edges starting 0 reaches any edge on a shortest deviation.
  # At each step choose an action, at opponent vertices it must be the profile's.
  X=[[self.v(z,'x',t,v)for v in range(n)]for t in range(n+1)]
  for t in range(n+1):self.one(X[t])
  self.add([X[0][0]])
  A=[self.v(z,'a',t)for t in range(n)]
  H=[self.v(z,'hit',t)for t in range(n)]
  self.add(H)
  for t,v in itertools.product(range(n),repeat=2):
   for i in range(k):
    # Alternative action permitted only for witness player's own vertices.
    self.add([-X[t][v],-p[i],A[t] if b(v) else -A[t],O[v][i]])
    # A selected hit flag entails this actor's target on taken edge.
    for e in range(2):
     na=A[t] if not e else -A[t]
     self.add([-H[t],-X[t][v],-p[i],na,T[v][e][i]])
   for e,w in itertools.product(range(2),range(n)):
    na=A[t] if not e else -A[t]
    self.add([-X[t][v],na,-E[v][e][w],X[t+1][w]])
 def decode(self,mod):
  n,k=self.n,self.k;m=set(mod)
  G=[[next(w for w in range(n) if self.E[v][e][w]in m)for e in range(2)]for v in range(n)]
  O=[next(p for p in range(k)if self.O[v][p]in m)for v in range(n)]
  T=[[sum(1<<p for p in range(k)if self.T[v][e][p]in m)for e in range(2)]for v in range(n)]
  return G,O,T

def equilibrium(G,O,T,ss,k,start=0):
 n=len(G);out=0;vis=0;v=start
 while not(vis>>v&1):
  vis|=1<<v;e=ss>>v&1;out|=T[v][e];v=G[v][e]
 for p in range(k):
  if out>>p&1:continue
  # BFS over permitted actions; hit any edge carrying target p.
  seen=1<<start;Q=[start]
  for v in Q:
   acts=(0,1)if O[v]==p else (ss>>v&1,)
   for e in acts:
    if T[v][e]>>p&1:return False
    w=G[v][e]
    if not(seen>>w&1):seen|=1<<w;Q.append(w)
 return True

def run(n,k,mode,edge_targets,budget,seed,cuts=False):
 rng=random.Random(seed);t0=time.monotonic()
 S=Synth(n,k,edge_targets,mode=='all',cuts=cuts)
 if mode!='all':
  # Include the extreme uniform profiles at the outset.
  S.profile(0);S.profile((1<<n)-1)
 rounds=0;best=1<<n
 while True:
  rounds+=1;S.s.conf_budget(budget);r=S.s.solve_limited()
  if r is not True:
   print('RESULT',n,k,mode,'edge_targets',edge_targets,r,'rounds',rounds,'profiles',len(S.seen),'vars',S.P.top,'clauses',S.clauses,'seconds',round(time.monotonic()-t0,3),'stats',S.s.accum_stats(),flush=True);return r
  G,O,T=S.decode(S.s.get_model())
  eq=[z for z in range(1<<n)if equilibrium(G,O,T,z,k)]
  assert not(set(eq)&S.seen),('SAT encoder mismatch',eq,S.seen,G,O,T)
  if len(eq)<best:
   best=len(eq);print('BEST',n,k,'NE',best,'covered',len(S.seen),'round',rounds,'sec',round(time.monotonic()-t0,3),flush=True)
  if not eq:
   obj={'n':n,'k':k,'G':G,'owner':O,'target':T,'start':0};print('COUNTEREXAMPLE',json.dumps(obj),flush=True);open(f'counterexample-{n}-{k}.json','w').write(json.dumps(obj,indent=2));return True
  rng.shuffle(eq)
  # Add 4 violated universal instances per SAT model, or all when few remain.
  for z in eq[:4]:S.profile(z)

if __name__=='__main__':
 n,k=int(sys.argv[1]),int(sys.argv[2]);mode=sys.argv[3]if len(sys.argv)>3 else 'cegis'
 edge=not(len(sys.argv)>4 and sys.argv[4]=='vertex');budget=int(sys.argv[5])if len(sys.argv)>5 else 200000
 run(n,k,mode,edge,budget,19,len(sys.argv)>6 and sys.argv[6]=='cuts')
