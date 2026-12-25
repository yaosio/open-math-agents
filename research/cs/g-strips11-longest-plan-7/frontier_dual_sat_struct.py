#!/usr/bin/env python3
"""Checkpoint SAT portfolio: two capped shortest-distance potentials, sparse
rank bounds from available/guaranteed graphs, and exact tight predecessor chain.
No global symmetry constraints or minimal-action assumption are imposed.
SAT candidates independently replayed; raw UNSAT solver results are not a
checked proof and do not remove a production checkpoint frontier."""
import argparse,collections,itertools,json,os,random,threading,time
from pysat.formula import CNF,IDPool
from pysat.solvers import Solver

def bits(x):
 while x:
  lo=x&-x;yield lo.bit_length()-1;x-=lo

def distances(adj,start):
 D=[999]*len(adj);D[start]=0;q=collections.deque([start])
 while q:
  u=q.popleft()
  for v in adj[u]:
   if D[v]==999:D[v]=D[u]+1;q.append(v)
 return D

def graph(n,A,clauses=None):
 N=1<<n;g=[[]for _ in range(N)];rg=[[]for _ in range(N)]
 for u in range(N):
  mask=sum(1<<(2*i+(u>>i&1))for i in range(n))
  for i in range(n):
   v=u^(1<<i);e=2*i+(v>>i&1)
   yes=bool(A[e]&mask) if clauses is None else any(c&mask==c for c in clauses[e])
   if yes:g[u].append(v);rg[v].append(u)
 return g,rg

def read_checkpoint(path):
 z=list(map(int,open(path).read().split()));n,L,g,allused,count=z[:5];i=5;out=[]
 for _ in range(count):
  a=[];c=[]
  for e in range(2*n):
   a.append(z[i]);k=z[i+1];i+=2;c.append(z[i:i+k]);i+=k
  out.append((a,c))
 assert i==len(z)
 return n,L,g,out

def encode(n,L,goal,A,clauses):
 N=1<<n;V=IDPool();F=CNF();T=V.id('T');F.append([T])
 def add(*xs):
  z=set(xs)
  if T in z:return
  z.discard(-T)
  if any(-x in z for x in z):return
  F.append(sorted(z))
 def OR(xs):
  z=list(dict.fromkeys(xs))
  if T in z:return T
  z=[x for x in z if x!=-T]
  if not z:return -T
  if len(z)==1:return z[0]
  q=V.id()
  for x in z:add(-x,q)
  add(-q,*z);return q
 def AND(xs):return -OR([-x for x in xs])
 g,rg=graph(n,A);m,rm=graph(n,A,clauses)
 avF,avB=distances(g,0),distances(rg,goal)
 guF,guB=distances(m,0),distances(rm,goal)
 if avF[goal]>L or guF[goal]<L:return None
 av=[avF,avB];gu=[guF,guB]
 origin=[0,goal];end=[goal,0]
 P=[[((u^origin[k]).bit_count()&1)for u in range(N)]for k in range(2)]
 cap=[[(L-P[k][u])//2 for u in range(N)]for k in range(2)]
 low=[[min((av[k][u]-P[k][u])//2,cap[k][u])for u in range(N)]for k in range(2)]
 high=[[min((gu[k][u]-P[k][u])//2,cap[k][u])for u in range(N)]for k in range(2)]
 for k in range(2):
  low[k][origin[k]]=high[k][origin[k]]=0
  low[k][end[k]]=high[k][end[k]]=cap[k][end[k]]
  if any(low[k][u]>high[k][u]for u in range(N)):return None
 def ge(k,u,t):
  if t<=low[k][u]:return T
  if t>high[k][u]:return -T
  return V.id(('rank',k,u,t))
 for k in range(2):
  for u in range(N):
   for t in range(low[k][u]+1,high[k][u]):add(-ge(k,u,t+1),ge(k,u,t))
 action={(p,e):V.id(('act',p,e))for e in range(2*n)for p in bits(A[e])}
 known={0:0,1:1,2:3,3:7,4:15,5:29,6:39}
 if L>known.get(n-1,(1<<(n-1))-1):
  for i in range(n):
   add(*(v for(p,e),v in action.items()if e==2*i+1))
   if not(goal>>i&1):add(*(v for(p,e),v in action.items()if e==2*i))
  for S in range(1,N-1):
   if not(S&goal):add(*(v for(p,e),v in action.items()if S>>(p//2)&1 and not(S>>(e//2)&1)))
   if S&1 and known[S.bit_count()]+known[n-S.bit_count()]<L:
    add(*(v for(p,e),v in action.items()if (S>>(p//2)&1)!=(S>>(e//2)&1)))
  minreset=0
  while minreset<n and ((n-minreset+1)*(1<<minreset)-1)<L:minreset+=1
  if minreset:
   for S in itertools.combinations(range(n),n-minreset+1):
    add(*(v for(p,e),v in action.items()if e%2==0 and e//2 in S))
 for e in range(2*n):
  for c in clauses[e]:add(*(action[p,e]for p in bits(c&A[e])))
 # True capped shortest distances can be chosen to satisfy F+B>=L at
 # every vertex, also at unreachable ones. Marked vertices have equality.
 mark=[-T]*N;Ksum=[]
 for u in range(N):
  H=(L-P[0][u]-P[1][u])//2;Ksum.append(H)
  assert L-P[0][u]-P[1][u]==2*H
  for t in range(cap[0][u]+1):add(ge(0,u,t+1),ge(1,u,H-t))
  if avF[u]+avB[u]<=L and low[0][u]+low[1][u]<=H<=high[0][u]+high[1][u]:
   mark[u]=V.id(('mark',u))
   for t in range(low[0][u],high[0][u]+1):add(-mark[u],-ge(0,u,t),-ge(1,u,H-t+1))
 add(mark[0]);add(mark[goal]);pred=[[]for _ in range(N)];bad_by_action={a:[]for a in action}
 for u in range(N):
  truth=sum(1<<(2*i+(u>>i&1))for i in range(n))
  for v in g[u]:
   i=(u^v).bit_length()-1;e=2*i+(v>>i&1)
   ena=T if any((c&truth)==c for c in clauses[e]) else OR([action[p,e]for p in bits(A[e]&truth)])
   violations=[]
   for k,x,y in [(0,u,v),(1,v,u)]:
    off=P[k][x]
    # A violation exists exactly when some threshold of y exceeds x+off.
    for t in range(low[k][y],high[k][y]+1):
     violation=AND([ge(k,y,t),-ge(k,x,t-off)])
     if violation!=-T:violations.append(violation)
   bad=OR(violations);add(-ena,-bad)
   for p in bits(A[e]&truth):bad_by_action[p,e].append(bad)
   if v==0 or mark[u]==-T or mark[v]==-T:continue
   off=P[0][u]
   if low[0][u]+off>high[0][v] or high[0][u]+off<low[0][v]:continue
   edge=V.id(('path',u,v));pred[v].append(edge)
   add(-edge,ena);add(-edge,mark[u]);add(-edge,mark[v])
   for k,x,y in [(0,u,v),(1,v,u)]:
    off=P[k][x]
    for t in range(low[k][x],high[k][x]+1):add(-edge,-ge(k,x,t),ge(k,y,t+off))
 for v in range(1,N):
  if mark[v]!=-T:add(-mark[v],*pred[v])
 for a,violations in bad_by_action.items():add(action[a],*violations)
 return F,action

def solve(n,L,g,A,C,seconds,solver):
 enc=encode(n,L,g,A,C)
 if enc is None:return False,None,0,0
 F,act=enc
 with Solver(name=solver,bootstrap_with=F.clauses)as s:
  timer=threading.Timer(seconds,s.interrupt);timer.daemon=True;timer.start()
  try:res=s.solve_limited(expect_interrupt=True)
  finally:timer.cancel()
  if res is True:
   model=set(s.get_model());chosen=[0]*(2*n)
   for (p,e),v in act.items():
    if v in model:chosen[e]|=1<<p
   for e in range(2*n):
    assert chosen[e]&~A[e]==0 and all(c&chosen[e] for c in C[e])
   d=distances(graph(n,chosen)[0],0)[g]
   assert d==L,(n,L,g,d)
   return res,chosen,F.nv,len(F.clauses)
  return res,None,F.nv,len(F.clauses)

def controls():
 r=random.Random(514);count=0;pos=0
 for n in (2,3,4):
  for _ in range(40):
   universe=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
   rules=r.sample(universe,r.randrange(3,min(11,len(universe))+1))
   A=[0]*(2*n);C=[[]for _ in A]
   for p,e in rules:A[e]|=1<<p
   for e in range(2*n):
    if A[e] and r.randrange(3)==0:
     c=A[e]
     if c.bit_count()>1:c&=~(1<<r.choice(list(bits(c))))
     C[e].append(c)
   g=r.randrange(1,1<<n);Ls=[L for L in range(1,1<<n)if L%2==g.bit_count()%2];L=r.choice(Ls)
   yes=False
   for chosen in itertools.chain.from_iterable(itertools.combinations(rules,k)for k in range(len(rules)+1)):
    B=[0]*(2*n)
    for p,e in chosen:B[e]|=1<<p
    if all(all(c&B[e] for c in C[e])for e in range(2*n)) and distances(graph(n,B)[0],0)[g]==L:yes=True;break
   res,_,_,_=solve(n,L,g,A,C,10,'g4');assert res is yes,(n,L,g,rules,C,yes,res)
   count+=1;pos+=yes
 print('dual frontier SAT independent exhaustive controls',count,'positive',pos)

def run(args):
 n,L,g,states=read_checkpoint(args.file)
 order=sorted(range(len(states)),key=lambda i:sum(x.bit_count()for x in states[i][0]))
 if args.reverse:order.reverse()
 for idx in order[:args.count]:
  A,C=states[idx];t=time.monotonic()
  res,chosen,nv,nc=solve(n,L,g,A,C,args.seconds,args.solver)
  print('frontier',idx,'available',sum(x.bit_count()for x in A),'clauses',sum(map(len,C)),'verdict',res,'vars',nv,'cnf',nc,'elapsed',round(time.monotonic()-t,3),flush=True)
  if res is True:
   def lit(p):return ('+'if p&1 else '-')+str(p//2+1)
   f='answer-dual-frontier-'+str(os.getpid())+'.txt'
   with open(f,'w')as o:
    print('vars',n,file=o)
    for e in range(2*n):
     for p in bits(chosen[e]):print('action',lit(p),lit(e),file=o)
    print('start','0'*n,file=o);print('goal',format(g,f'0{n}b')[::-1],file=o)
   print('FOUND VALID DISTANCE',L,'answer',f,flush=True);return

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--controls',action='store_true');p.add_argument('--file');p.add_argument('--count',type=int,default=10);p.add_argument('--seconds',type=float,default=15);p.add_argument('--solver',default='g4');p.add_argument('--reverse',action='store_true');a=p.parse_args()
 if a.controls:controls()
 else:run(a)
