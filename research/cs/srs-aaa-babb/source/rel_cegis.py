"""Synchronous regular-relation certificates for the recursive G_k graphs.
A0/A1 overapprox 0/1 edges; C_r overapprox 0-step-count residue r.
All proof conditions checked by exact triple-product reachability over
arbitrary lengths (prefix recursion and composition).
"""
import sys,itertools,collections,time,json,os
sys.path.insert(0,'/tmp/nash-pysat')
from pysat.solvers import Solver
from pysat.formula import IDPool
REL=['A0','A1','C0','C1','C2']
def pair(a,b):return 3*a+b
def rank(w,typ):
 for i,c in enumerate(w):
  a,b=divmod(int(c),3)
  if a!=b:return 'strict' if b==(0 if (i<2 if typ=='A' else i==0) else (1 if (i%2==0 if typ=='A' else i%2==1) else 0)) else 'bad'
 return 'eq'
# rank A preferences 0,0,1,0,1,...; rank B 0,1,0,1...
def rankstep(q,c,typ):
 if q in (4,5):return q
 a,b=divmod(c,3)
 t=(0 if q<2 else 1 if q==2 else 0) if typ=='A' else (0 if q%2==0 else 1)
 if a!=b:return 4 if b==t else 5
 if typ=='A':return q+1 if q<3 else 2
 return 1-q
def wrap(D,name):
 T,F=D;typ='B' if name=='A1' else 'A';Q=[(0,0)];M={Q[0]:0};R=[];A=[]
 for i,k in Q:
  A.append((k==4 and F[i]) or (name=='C0' and k<4))
  row=[]
  for c in range(9):
   z=T[i][c],rankstep(k,c,typ)
   if z not in M:M[z]=len(Q);Q.append(z)
   row.append(M[z])
  R.append(row)
 return R,A
def r2():
 return ([[1 if b==(a+1)%3 else 2 for a,b in itertools.product(range(3),repeat=2)],[1 if a==b else 2 for a,b in itertools.product(range(3),repeat=2)],[2]*9],[True,True,False])
R2=r2()
def run(D,w):
 q=0
 for c in w:q=D[0][q][int(c)]
 return D[1][q]
def compose_bad(P,Q,R,pref=None):
 T,F=P;U,G=Q;V,H=R
 st=(0,0,0 if pref is None else V[0][pref]);queue=collections.deque([st]);seen={st:None}
 # Precompute triple digits.
 triples=[(pair(a,b),pair(b,c),pair(a,c)) for a,b,c in itertools.product(range(3),repeat=3)]
 while queue:
  i,j,k=queue.popleft()
  if F[i] and G[j] and not H[k]:
   x,y,z=[],[],[];u=(i,j,k)
   while seen[u] is not None:
    u,e=seen[u];a,b,c=e;x.append(str(a));y.append(str(b));z.append(str(c))
   x=''.join(reversed(x));y=''.join(reversed(y));z=''.join(reversed(z))
   if pref is not None:z=str(pref)+z
   return x,y,z
  for a,b,c in triples:
   s=T[i][a],U[j][b],V[k][c]
   if s not in seen:seen[s]=((i,j,k),(a,b,c));queue.append(s)
def validate(D):
 W={name:wrap(d,name) for name,d in D.items()};W['R2']=R2
 bad=[]
 for i in range(3):
  p=f'C{i}';q='A0';r=f'C{(i+1)%3}'
  w=compose_bad(W[p],W[q],W[r])
  if w:bad.append((p,q,r,*w))
 for a in range(3):
  for b in (0,1):
   p=f'C{(b-a)%3}';q='A1' if b==0 else 'R2';r=f'A{b}';pref=pair(a,0)
   w=compose_bad(W[p],W[q],W[r],pref)
   if w:bad.append((p,q,r,*w))
 return bad
class Synthesis:
 def __init__(self,n,records):
  self.n=n;self.pool=IDPool();self.s=Solver(name='glucose42');self.words={};self.T={};self.F={}
  self.true=self.pool.id(('true',));self.s.add_clause([self.true])
  for name in REL:
   self.T[name]=[[[self.pool.id((name,'T',i,c,j)) for j in range(n)] for c in range(9)] for i in range(n)]
   self.F[name]=[self.pool.id((name,'F',i)) for i in range(n)]
   for i in range(n):
    for c in range(9):self.one(self.T[name][i][c])
   # canonical reachable BFS numbering
   for j in range(2,n):
    for k in range(9*n):
     i,c=divmod(k,9);self.s.add_clause([-self.T[name][i][c][j]]+[self.T[name][l//9][l%9][j-1] for l in range(k)])
  for e in records:self.add(e)
  if os.path.exists('srs-aaa-babb/source/rel-training.json'):
   for a,w in json.load(open('srs-aaa-babb/source/rel-training.json')):
    self.s.add_clause([self.acc(a,w)])
 def one(self,vs):
  self.s.add_clause(vs)
  for a,b in itertools.combinations(vs,2):self.s.add_clause([-a,-b])
 def word(self,name,w):
  p=self.pool.id;n=self.n;key=name,w
  if key in self.words:return self.words[key]
  Q=[p((name,'Q',w,i)) for i in range(n)];A=p((name,'A',w));self.one(Q);self.words[key]=Q,A
  if not w:self.s.add_clause([Q[0]])
  else:
   U,_=self.word(name,w[:-1]);c=int(w[-1])
   for i in range(n):
    for j in range(n):self.s.add_clause([-U[i],-self.T[name][i][c][j],Q[j]])
  for i in range(n):
   self.s.add_clause([-Q[i],-self.F[name][i],A]);self.s.add_clause([-Q[i],self.F[name][i],-A])
  return Q,A
 def acc(self,name,w):
  if name=='R2':return self.true if run(R2,w) else -self.true
  r=rank(w,'B' if name=='A1' else 'A')
  if r=='eq' and name=='C0':return self.true
  if r!='strict':return -self.true
  return self.word(name,w)[1]
 def add(self,e):
  p,q,r,x,y,z=e
  self.s.add_clause([-self.acc(p,x),-self.acc(q,y),self.acc(r,z)])
 def dfa(self):
  self.s.conf_budget(100000);s=self.s.solve_limited(expect_interrupt=True)
  if s is None:raise TimeoutError
  if not s:return None
  m=set(x for x in self.s.get_model() if x>0)
  return {a:([[next(j for j in range(self.n) if self.T[a][i][c][j] in m) for c in range(9)] for i in range(self.n)],[f in m for f in self.F[a]]) for a in REL}
if __name__=='__main__':
 path=sys.argv[1];start=int(sys.argv[2]);end=int(sys.argv[3]);records=json.load(open(path)) if os.path.exists(path) else []
 seen=set(tuple(x) for x in records)
 for n in range(start,end+1):
  S=Synthesis(n,records);t=time.monotonic();k=0
  while True:
   try:D=S.dfa()
   except TimeoutError:print('UNKNOWN budget',n,k,'time',time.monotonic()-t,flush=True);break
   if D is None:print('UNSAT rank-constrained',n,k,'time',time.monotonic()-t,flush=True);break
   bad=validate(D)
   if not bad:
    print('GLOBAL RELATION CERTIFICATE',n,D,flush=True);json.dump(D,open(path+'.certificate','w'));sys.exit(0)
   new=0
   for e in bad:
    if tuple(e) in seen:continue
    p,q,r,x,y,z=e
    W={name:wrap(d,name) for name,d in D.items()};W['R2']=R2
    assert run(W[p],x) and run(W[q],y) and not run(W[r],z)
    S.add(e);records.append(e);seen.add(tuple(e));new+=1
   assert new;k+=1
   if k%20==0:print(n,k,'samples',len(records),'time',time.monotonic()-t,flush=True);json.dump(records,open(path,'w'))
   if time.monotonic()-t>90:print('UNKNOWN time',n,k,flush=True);break
  json.dump(records,open(path,'w'));S.s.delete()
